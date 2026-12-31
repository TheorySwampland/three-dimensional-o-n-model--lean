module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Exterior

/-! The band-uniform exterior estimate gives commutation of the
interior algebra with tests in the full exterior. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (Bit data)
open Equator.Plane.Bridge (Config Row)
open UniqueCFT.Entropy
open Length (Band)
open scoped Topology InnerProductSpace


open Light.Plane (rowOn nested nested_le rectangle samplePoint InRect)
open Light.Frequency (displaced order)
open Surface.Strip (Tested)
open Lower.Duality (separated)
open Ultra (operators)
open Set

section

variable (χ : ℕ → Band)
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Index}
  (hV : (V : Filter Index) ≤ Light.mesh U) (ht : Tendsto t U atTop)

/-- A rectangle of bounded support and an arbitrary joint exterior reading at
a positive distance have vanishing high-energy cross terms after a positive heat step. -/
def ExteriorTest : Prop :=
  ∀ {a b : ℂ} {δ : ℝ}, 0 < δ → ∀ {Q P : Patch},
    (∀ᶠ p : Index in V, ∀ x ∈ Q p.1 p.2.1, samplePoint t p.1 x ∈ rectangle a b) →
    (∀ᶠ p : Index in V, ∀ y ∈ P p.1 p.2.1, ∀ z ∈ rectangle a b,
      δ ≤ dist (samplePoint t p.1 y) z) →
    ∀ X Y, Light.Wave.On V Q X → Light.Wave.On V P Y →
      ∃ s : ℝ, 0 < s ∧ Tested χ hV ht s X Y

variable {χ hV ht} {a b : ℂ} {δ : ℝ} {Q P : Patch}

theorem ExteriorTest.commute (h : ExteriorTest χ hV ht) (hδ : 0 < δ)
    (hQ : ∀ᶠ p : Index in V, ∀ x ∈ Q p.1 p.2.1, samplePoint t p.1 x ∈ rectangle a b)
    (hP : ∀ᶠ p : Index in V, ∀ y ∈ P p.1 p.2.1, ∀ z ∈ rectangle a b,
      δ ≤ dist (samplePoint t p.1 y) z)
    {X Y : Light.Ultra.operators Light.Wave.Layer}
    (hX : Light.Wave.On V Q X) (hY : Light.Wave.On V P Y) :
    Commute (observe χ hV ht X) (observe χ hV ht Y) := by
  obtain ⟨s,hs,hXY⟩ := h hδ hQ hP X Y hX hY
  have hR : InRect V t (rectangle a b) Q := ⟨a,b,Subset.rfl,hQ⟩
  apply tested_commute χ hV ht hs (hX.commute hY ?_) hXY hR.framed hX
  filter_upwards [hQ,hP] with p hq hp
  apply Equator.Plane.block_disjoint
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact (hδ.trans_le (hp x hy _ (hq x hx))).ne (dist_self _).symm

end

/-- Choose a common bound with room for a strict bounded approximation. -/
theorem common_bound (χ : ℕ → Band)
    (W : Ultrafilter (ℕ × ℕ)) (X Y : operators Light.Wave.Layer) (L : ℝ) :
    ∃ K : ℝ, 0 < K ∧ L ≤ K ∧ (∀ p, ‖X.val p‖ ≤ K) ∧
      ∀ i, ‖Edge.rowWeak (χ i) W i Y‖ < K := by
  obtain ⟨A, hA⟩ := X.property
  obtain ⟨D, hD⟩ := (Edge.genuine χ W Y).property
  let R := max (max A D) (max L 0)
  have hR : max A D ≤ R := le_max_left _ _
  have hL : max L 0 ≤ R := le_max_right _ _
  exact ⟨R+1, ((le_max_right _ _).trans hL).trans_lt (lt_add_one R),
    ((le_max_left _ _).trans hL).trans (lt_add_one R).le,
    fun p => (hA p).trans (((le_max_left _ _).trans hR).trans (lt_add_one R).le),
    fun i => (hD i).trans_lt (((le_max_right _ _).trans hR).trans_lt (lt_add_one R))⟩

variable (χ : ℕ → Band) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

/-- A finite exterior test for both parities suffices even for the entire
complementary lattice as the second support. -/
theorem exterior_test (ht : Tendsto t U atTop)
    (hm : Tendsto (fun i => Real.exp (t i) * Thermal.m (χ i)) U (𝓝 0)) (h : Strip.ExteriorEstimate) :
    ExteriorTest χ (nested_le U hW) ht := by
  intro a b δ hδ Q P hQ hP X Y hX hY
  obtain ⟨K, hK, _, hXK, hYK⟩ := common_bound χ W X Y 0
  obtain ⟨s, hs, he⟩ := h a b (δ/2) K (half_pos hδ) hK
  have hsep : ∀ᶠ i in U, ∃ B : Finset Sweep.Site, rowOn W X i B ∧ Light.Edge.rowOutside W Y i B :=
    (Light.Edge.rows_of_rectangle hW hδ hQ hP hX hY).mono fun _ hi => ⟨_, hi⟩
  let r (i : ℕ) := Real.exp (t i) / 2
  have hr : Tendsto r U atTop := (Real.tendsto_exp_atTop.comp ht).atTop_div_const zero_lt_two
  have hm' : Tendsto (fun i => r i * Thermal.m (χ i)) U (𝓝 0) := by
    simpa only [r, div_mul_eq_mul_div, zero_div] using hm.div_const 2
  have hn : ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ᶠ i in U, ∀ odd : Bool,
      ‖displaced (step (χ i)) ((Edge.genuine χ W X).val i) ((Edge.genuine χ W Y).val i) odd
        (order κ (r i)) (Energy.ticks (r i) s)‖ ≤ K*K*Real.exp (-(order κ (r i) : ℝ)) := by
    filter_upwards [he] with κ hκ
    obtain ⟨η,hη,hκ⟩ := hκ
    filter_upwards [separated hW hδ hQ hP hX hY, hr.eventually hκ,
      hm'.eventually_lt_const hη] with i hi he' hiβ
    obtain ⟨B, C, hx, hy, hB, hC⟩ := hi
    obtain ⟨S, hE, hS⟩ := finite_outside (χ i) hW hy (hYK i)
    intro odd
    rw [Edge.genuine_apply, Edge.genuine_apply]
    apply displaced_bound (χ i) hW hx hXK hE hS
    rintro T S hT ⟨E, hd, hS⟩
    exact he' (χ i) hiβ B E hB (hC E hd) T S hT hS odd
  exact ⟨s, hs, Strip.tested_of_whole χ hW ht hs hsep
    (Strip.vanishes_of_norm_bound χ hr hn)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality
end
