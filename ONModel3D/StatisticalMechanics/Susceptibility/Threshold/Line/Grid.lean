module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Match
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact.Bound
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.History
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Mesh

/-! The full-lattice and radial conventions at one observation scale.
The lattice mesh is four times the terminal radius. The weak reader
uses radius one eighth of its observation radius, at a cost of three
additional dyadic levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line

open QuantumFieldTheory.SpinField Critical Planar.Scaling Planar.Scaling.Thermal Filter
open Critical.Interaction hiding radius
open Bond (State Observable width)
open Bond.Single.History.Moment (DX)
open Bond.Single.Barrier.Compact.Variable (source)
open Uniqueness (Realizes)
open Uniqueness.Rank.Radial.Wall
open Read.Word.Variable (Reader innerWall innerWall_norm)
open Infrared.Correlation (tick tick_unit)
open scoped InnerProductSpace Topology

/-- All radii on one row have the same base and observable. -/
def grid (ν : State) (N : ℕ → ℕ) (U : ℕ → Observable) (i : ℕ) :=
  Projection.row ν (N i) (U i)

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {N i k : ℕ → ℕ} {p : Ultrafilter ℕ} {X U : ℕ → Observable}
    {W : ℕ → Projection.Space ν} {Δ : ℝ}

theorem grid_width (N i k : ℕ → ℕ) {j m : ℕ} (hj : m ≤ k j) :
    width (tick m) (Projection.mesh (N ∘ i) k j) = (2:ℝ)^(k j-m)*N (i j) := by
  rw [Projection.width_scaled,Projection.width_mesh,tick,← mul_assoc,mul_comm ((2:ℝ)^m)⁻¹,
    ← pow_sub₀ _ two_ne_zero hj]
  rfl

variable (hν : IsFreeBoundaryState NonGaussian.betaChi ν)
include hν

theorem grid_norm {j : ℕ} (hw : W j = Projection.vec ν (X j)) :
    DX ν (X j) (width 1 (Projection.mesh (N ∘ i) k j)) =
      ‖(grid ν N U (i j)).P (k j) (W j)‖ := by
  rw [← Projection.D_eq_DX hν,Projection.width_mesh,hw]
  rfl

theorem grid_pair {j : ℕ} (hw : W j = Projection.vec ν (X j))
    (hn : ‖(grid ν N U (i j)).P (k j) (W j)‖ = 1) :
    ⟪source ν (Projection.mesh (N ∘ i) k j) (X j),
      source ν (Projection.mesh (N ∘ i) k j) (U (i j))⟫_ℝ =
    ⟪(grid ν N U (i j)).P (k j) (W j),(grid ν N U (i j)).P (k j) (grid ν N U (i j)).U⟫_ℝ /
      (grid ν N U (i j)).D (k j) := by
  rw [source, source, grid_norm (N := N) (i := i) (k := k) (U := U) hν hw,hn,inv_one,one_smul,
    real_inner_smul_right,← Projection.D_eq_DX hν,← Projection.P_eq_predicted hν,
    ← Projection.P_eq_predicted hν,Projection.width_mesh,hw,inv_mul_eq_div]
  rfl

theorem grid_inner {j m : ℕ} (hj : m+3 ≤ k j)
    (hw : W j = Projection.vec ν (X j))
    (hn : ‖(grid ν N U (i j)).P (k j) (W j)‖ = 1) :
    ‖innerWall ν ⟨tick m,(tick_unit m).1⟩ (Projection.mesh (N ∘ i) k j) (X j)‖ =
      ‖(grid ν N U (i j)).P (k j-(m+3)) (W j)‖ := by
  have he := (grid_norm (N := N) (i := i) (k := k) (U := U) hν hw).trans hn
  have ht : tick m / 8 = tick (m+3) := by
    rw [Infrared.Correlation.tick_add]
    norm_num [tick]
    ring
  rw [innerWall_norm _ (zero_lt_one.trans_eq he.symm),he,div_one,← Projection.D_eq_DX hν]
  simp only [ht,grid_width N i k hj,hw]
  rfl

theorem grid_bound (hS : IsRawField S) (h : Realizes ν S f (Projection.mesh (N ∘ i) k) Q)
    (hk : (p : Filter ℕ) ≤ atTop) (ht : Tendsto k atTop atTop)
    (hw : ∀ᶠ j in p, W j = Projection.vec ν (X j))
    (hn : ∀ j, ‖(grid ν N U (i j)).P (k j) (W j)‖ = 1)
    {sc : Scales Q Δ} {m : ℕ} {x : Read.space Q Δ} {c : ℝ}
    (hx : Reader ν hS f h.pos p sc ⟨tick m,(tick_unit m).1⟩ X x)
    (hc : ∀ᶠ j in p, ‖(grid ν N U (i j)).P (k j-(m+3)) (W j)‖ ≤ c) : ‖x‖ ≤ c := by
  refine Compact.reader_le hS h hk hx ?_
  filter_upwards [(ht.mono_left hk).eventually_ge_atTop (m+3),hw,hc] with j hj hs hb
  exact (grid_inner hν hj hs (hn j)).trans_le hb

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line
end
