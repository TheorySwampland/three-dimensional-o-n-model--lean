module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Grid
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Gap.Pair
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit.Ground
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit.Neutral
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact.Result

/-! A signed scalar on the same grid as the reference. Its unit prediction
has a strong magnetic limit, while the smaller radii need only weak wall
bounds. Positivity of the signed combination is never assumed. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line

open Filter MeasureTheory QuantumFieldTheory.SpinField
open Critical Critical.Interaction Planar Planar.Scaling Thermal
open NonGaussian (betaChi)
open Equator.Law (dimension)
open Equator.Rigid (normalizedKernel)
open Equator.Rigid.Special (primaryLaws)
open Equator.Rigid.Special.Radial (primary_dimension primary_system)
open Bond (State Observable Magnetic)
open Bond.Single.Barrier.Compact (StrongOn)
open Bond.Single.Barrier.Compact.Variable (source)
open Uniqueness (Realizes)
open Uniqueness.Rank.Radial
open Angular.Level (centered_iff)
open Stress.Insertion.Radial (unit_one)
open Dose.Recovery (candidate)
open Infrared.Correlation (tick tick_unit)
open scoped InnerProductSpace Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {N i k r : ℕ → ℕ} {p : Ultrafilter ℕ} {X U : ℕ → Observable}
    {W : ℕ → Projection.Space ν} {b ρ M τ : ℝ}

theorem signed (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f)
    (h : Realizes ν S f (Projection.mesh (N ∘ i) k) Q)
    (hk : (p : Filter ℕ) ≤ atTop) (ht : Tendsto k atTop atTop)
    (hw : ∀ᶠ j in p, W j = Projection.vec ν (X j))
    (hn : ∀ j, ‖(grid ν N U (i j)).P (k j) (W j)‖ = 1)
    (ha : Compact.Input ν p (Projection.mesh (N ∘ i) k) r X ρ M)
    (hs : ∀ᶠ j in p, Unit.Scalar (X j))
    (hc : ∀ᶠ j in p, ∫ σ, X j σ ∂ν.toMeasure = 0)
    (hb : b = (2:ℝ)^(candidate f Q))
    {g : Dose.Leg.Geometry (normalizedKernel Q) (dimension f Q)}
    {w : Magnetic Q}
    (hu : Wall.Read.Realization Q (dimension f Q) τ w (Unit.epsilon g (candidate f Q)))
    (hh : StrongOn hS f h.pos p
      (fun j => source ν (Projection.mesh (N ∘ i) k j) (U (i j))) w) :
    Matched (grid ν N U) i k W b := by
  obtain ⟨v,x,hx,hv⟩ := Compact.moving hν hS hf hQ h hk ha
  have sc := (primary_dimension hν hS hf hQ).1
  obtain ⟨Z,hZ,rfl,hR⟩ := Compact.inverse hν hS hf hQ h hk sc ha hx hv
  have sys := primary_system hν hS hf hQ
  have hz := centered_iff.mpr (Unit.neutral hν hS hf hQ g h.pos hs hc
    (Compact.measures hν hS hf h hk sys.regular.products ha le_rfl (hR 1 unit_one)))
  obtain ⟨hm,hl,_⟩ := Primary.line hν hS hf hQ g
  have he : Unit.epsilon g (candidate f Q) ∈
      Angular.Level.front (normalizedKernel Q) (dimension f Q) (candidate f Q) := by
    rw [hl]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  obtain ⟨q,_,_⟩ := Primary.angular hν hS hf hQ
  refine Radial.matched hν hS hf hQ hk hb hZ hz he.1 hu.radial (hm.eigen q he)
    ?_ ?_ (loss := 3) ?_
  · rw [hx.radial]
    exact tendsto_const_nhds.congr fun j => (hn j).symm
  · refine (Gap.pair_limit hν hS hf hQ h hk hx hu hv hh).congr' ?_
    filter_upwards [hw] with j hj
    exact grid_pair hν hj (hn j)
  intro m c h₁
  exact grid_bound hν hS h hk ht hw hn (hR _ (tick_unit m)) h₁

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line
