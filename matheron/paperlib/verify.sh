#!/bin/sh
set -eu

# Usage: ./matheron/paperlib/verify.sh /path/to/formal-papers
# Alternatively, supply Lean and its already built dependencies on PATH
# and LEAN_PATH, respectively, and invoke this script without arguments.
here=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
if [ "$#" -eq 1 ]; then
  cd "$1"
  pin=73c76b4ba5589d4214cc55baeacc7d3984d29c86
  [ "$(git rev-parse HEAD)" = "$pin" ] || {
    echo "Expected formal-papers v4.36.0 ($pin)" >&2
    exit 1
  }
  exec lake env sh "$here/verify.sh"
fi
[ "$#" -eq 0 ] || { echo "Expected at most one PaperLib checkout" >&2; exit 1; }
case "$(lean --version)" in
  *"version 4.36.0,"*) ;;
  *) echo "Use the Lean 4.36.0 toolchain from formal-papers" >&2; exit 1 ;;
esac
src="$here/.."
work="$src/../.lake/build/matheron-4.36"
mkdir -p "$work"
export LEAN_PATH="$work:${LEAN_PATH:-}"
for mod in VerifyAxioms Bodies Radius Profiles Contact Widths Reduction Transforms Laplace \
    Compactness Scaling Shifts Radial Boundary Sharpness Threshold; do
  lean -DwarningAsError=true -R "$src" -o "$work/$mod.olean" "$src/$mod.lean"
done
for mod in Minkowski Even Spectral Localization Continuation Assembly Tails Strips Kernel \
    Layers HadamardSplit Rays LineFactors DiskType Gluing Coefficients DualFourier \
    ShiftProducts HalfPlane ReflectedProducts Subproducts RealRays CauchyJets CommonGerm \
    LogProduct CommonMoments RegularMoments HarmonicComparison HarmonicProduct HarmonicLift \
    ReflectedCut ZeroCounts ZeroTail CutError TraceEstimate ZeroCluster LocalClusters \
    UniformMoments RealSlice GenericFamily CommonClusters ClusterCount LocalModels \
    QuotientCircle BoundedQuotient PolynomialFamily GCDNumerator HolomorphicGCD FiniteTraces \
    ClusterLabels PolynomialChart DiscPolynomial LiuFactorization LiuFourier PWContour \
    PWGaussian PWBound PWSupport PWInversion PaleyWiener LiuInverses RadialSurface \
    StripCylinder StripIntegrals BoundaryShell GeometricTrace ShiftDistance ShiftBounds \
    WeakField ShiftField PhysicalField PhysicalPair ExitEnergy ExitTest ExitExpansion ExitLimit \
    ExitIdentity PhysicalExit WeightFirst WeightSecond WeightBound PhysicalEnergy \
    CapContraction CapMass CapEstimate CapGeometry CapCenter CapSelection CapShell CapPacking \
    PhysicalCaps TangentExit TangentWindow WindowFrame WindowNorm WindowPairing DepthRay \
    DepthChart DepthVolume DepthSlab DepthEnergy DepthSupport DepthWindow DepthTrace DepthFlux \
    WeakStrips StripDensity LayerExtraction DepthLaw DepthSamples NormalKernel NormalWeight \
    ConeCells ConeRegular ConePatch BoundaryEstimates LaplaceApproximation CapPolar NormalShift \
    NormalProducts ConeFan ConeComparison PlaneDepth PlaneTests PlaneNormal NormalComparison \
    Criterion SharpCriterion MixedDirections LowDimension SupportFaces ProductSplit \
    DifferenceStability GraphModuli SupportSummands RateSigns ScaleMeans RateCompact MeanTests \
    LogGrid JointGrowth GrowthReduction RealDiameter LogEnvelope RayEnvelope RealAxis RayLimit \
    CircleLimit AnalyticDisk QuadraticContact DiskConvex MinkowskiSplit ProductCoordinates \
    ProductVolume ClassificationFour SummandRank TransformConverse \
    IntervalExtrusion VerticalSlices FibreIntegral FibreEntire FibreDefect FibreAlternative \
    TransformCoordinates FibreTransfer Mixing FibreSums LineCharts SharedFive AuxiliaryProduct \
    TriangleMix Prism ShearProduct ClassificationFive DirectPair DirectCoordinates \
    RemoveTriangle TransferDirect SharedLine FixedSections SectionVolume SixFrontier \
    ThreeModes PlaneTransforms FactorVolume FactorDirect DifferenceProduct UniformSections \
    IrreducibleSix SelectedSix HorizontalJets FiniteRays ScaledSections ModeProduct SquareModes BoundaryLevels BoundaryArea \
    BoundaryMinimum BoundaryVariation BoundaryLayers BoundaryTest BoundaryWitness FiveAreas \
    Reassignment ParallelRemainders HorizontalDensity HorizontalRank SquareProfile ScaleRange \
    SquareCoefficients SquareTensor SquareTiles SquareProduct SquareFamily SquareSum \
    SquareScale SquareFamilies SquareRegularity RemainingSix \
    MixedPlane SignVariation MeanSupport MeanIntegral MeanSlices MeanReduction MeanFrame \
    MeanCoordinates MeanTransfer MeanSymmetry MeanThick OddDensity OddMeasure MeanLaw \
    WallExit WallBand WallLimit WallSections WallProjection WallOdd WallFlux WallVariation \
    WallFormula WallLayers WallBoundary WallFrame WallUniform WallTest \
    MomentSeries MomentRigidity MomentBalance MomentParseval MomentIndependence MomentParity \
    MomentEndpoints MomentPrism MomentProducts MomentSections MomentTest MomentLift \
    MomentPolynomial MomentEdges MomentKernel MomentFamily MomentCopies AffineCopies \
    MomentAxes HomotheticSections \
    TransportPlane TransportLevel TransportMirror TransportDifferential TransportCentre \
    TransportTests TransportCharts TransportJacobian TransportLocal TransportRigidity \
    TransportDisks TransportAverages TransportObstruction \
    HorizontalParity HorizontalArea HorizontalLaw HorizontalLink HorizontalWidth \
    HorizontalReduction HorizontalBarycentre HorizontalSeparation \
    HorizontalWindow HorizontalLens HorizontalMean HorizontalModels \
    LensBasic LensContacts LensDistance LensRadial LensReal LensReflection \
    LensSymmetry LensTilt LensLayers LensContract LensDeficit LensEdges \
    LensCut LensMaximum LensSlide LensTriangle LensRigidity \
    PolygonCentre FaceAxes CapSlide LensCapGeometry CapPatch CapTrace \
    LensLongFace LensPolygon LensVariation LensJump LensPrimitive LensKernel LensLobes LensMoving LensStrip \
    SliceFirst SlicePlane SliceQuadratic SliceRank SliceSummand SliceSegment \
    EdgePolynomial ChordJump EdgePole ChordMass ChordVolume ChordZero EdgeQuadratic HexagonBound \
    ExpSlopes KnotTrace ChordPlateau CornerSigns CornerBranches CornerMixed \
    ArcPair RootSector CosineEscape EndWeights \
    ContactGrid ContactZeros ContactPhase ContactHarmonics TangentProfiles \
    TruncatedKernel ZeroBlocks BlockCost PolePotential SlopePolynomial \
    AngularDates AngularCover AngularCells TwoScales SplitExcess TiltExcess CommonFrequency \
    AngularGeometry AngularGroup AngularAnchor ChordFrequency ChordDensity \
    ProjectedExcess ScaleGap SectionScales FaceTilt ContactScales; do
  lean -DwarningAsError=true -R "$here" -o "$work/$mod.olean" "$here/$mod.lean"
done
lean -DwarningAsError=true -R "$here" "$here/SurfaceAudit.lean"
