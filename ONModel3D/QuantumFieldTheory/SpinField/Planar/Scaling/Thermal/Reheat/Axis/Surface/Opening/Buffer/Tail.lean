module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Buffer.Extract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Buffer.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Frame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single distant square suffices for any fixed accuracy. The
column width is chosen first, so only fixed physical multiples of
the mesh scale enter the thermal information bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Buffer

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Finset UniqueCFT.Entropy
open Equator.Loop.Time.Light
open Equator.Plane (data layer place block)
open Equator.Prior (flat)
open Equator.Prior.Square (shannon)
open Equator.Arm.Opening.Guard (Column spot_le spot_place place_box mem_box)
open Equator.Plane.Limit (eventually_layer)
open Recovery.Plane.Hole.Layer (Region holes room)
open scoped Topology


/-- Retain all planar sites within one scale of the specified column. -/
def Screen (β : Band) (ε w r : ℝ) : Prop :=
  ∀ ω : Circle × ℂ, ω.2 ∈ Sweep.cell → ∀ᶠ n in atTop, ∀ M X : Finset Sweep.Site,
    M ⊆ layer n → X ⊆ layer n \ M → (∀ i ∈ X, Sweep.position ω i ∈ Column w r) →
    (∀ i ∈ layer n, ∀ j ∈ X, ‖Sweep.position ω i - Sweep.position ω j‖ ≤ 1*r → i ∈ M ∪ X) →
      Equator.Prior.cmi (sample β n) (flat M) (flat X) (flat (layer n \ (M ∪ X))) ≤ ε

def Screens : Prop := ∀ ε > (0:ℝ), ∃ w > (0:ℝ), w ≤ 1 ∧
  Guard.Eventual fun β r => Screen β ε w r

private theorem tail (β : Band) {Y : Finset Sweep.Site} {ε w r : ℝ}
    (hε : 0 < ε) (hr : 0 ≤ r) (hw : w ≤ 1)
    (hb : ∀ j ∈ Y, 2 * ‖place j‖ ≤ w*r) (hs : Screen β (ε/2) w r) :
    Tail β Y ε := by
  let ω : Circle × ℂ := (1,0)
  have hω : ω.2 ∈ Sweep.cell := by
    rw [Sweep.mem_cell]
    norm_num [ω, Set.Ico]
  have hzero : place (0 : Sweep.Site) = 0 := by
    funext i
    fin_cases i <;> rfl
  have hB (j : Sweep.Site) (hj : j ∈ Y) : ‖Sweep.position ω j‖ ≤ w*r := by
    refine le_trans ?_ (hb j hj)
    have h := spot_le ω (place j) (place 0)
    rw [spot_place, spot_place, hzero, sub_zero] at h
    simpa only [Sweep.position, ω, map_zero, add_zero, sub_zero] using h
  have hwr := (mul_le_mul_of_nonneg_right hw hr).trans_eq (one_mul r)
  filter_upwards [eventually_layer Y, eventually_ge_atTop ⌈2*r + 2⌉₊] with m hY hm
  refine ⟨hY, ?_⟩
  let M := layer m \ Y
  have hu : M ∪ Y = layer m := sdiff_union_of_subset hY
  have hcol (j : Sweep.Site) (hj : j ∈ Y) : Sweep.position ω j ∈ Column w r :=
    ⟨(Complex.abs_re_le_norm _).trans (hB j hj),
      (Complex.abs_im_le_norm _).trans (by linarith only [hB j hj, hwr, hr])⟩
  have hnear (i j : Sweep.Site) (hj : j ∈ Y)
      (hij : ‖Sweep.position ω i - Sweep.position ω j‖ ≤ 1*r) : i ∈ layer m := by
    have hi : ‖Sweep.position ω i‖ ≤ 2*r := by
      linarith only [norm_sub_norm_le (Sweep.position ω i) (Sweep.position ω j), hB j hj, hij, hwr]
    have hi' := Equator.Arm.Opening.Guard.bounded hω (x := place i) (K := 2*r) rfl
      (by simpa only [spot_place] using hi)
    have hceil : 2*r+2 ≤ (m:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
    exact place_box.mp (Equator.Arm.Opening.Guard.mem_box.mpr (hi'.trans hceil))
  filter_upwards [hs ω hω, eventually_layer (layer m)] with n hn hmn
  refine ⟨hmn, ?_⟩
  have hM : M ⊆ layer n := sdiff_subset.trans hmn
  have hX : Y ⊆ layer n \ M := fun i hi =>
    mem_sdiff.mpr ⟨hmn (hY hi), fun hM' => (mem_sdiff.mp hM').2 hi⟩
  have h := hn M Y hM hX hcol (fun i _ j hj hij => by rw [hu]; exact hnear i j hj hij)
  have ht := digits_limit β (hY.trans hmn) hM (show Disjoint Y M from sdiff_disjoint.symm)
  rw [union_comm M Y] at h
  filter_upwards [ht.eventually_le_const (h.trans_lt (half_lt_self hε))] with k hk
  change cmi _ _ (block k M) _ ≤ ε
  rw [← hu, union_comm M Y, Equator.Plane.block_sdiff k (layer n), Equator.Plane.block_union]
  exact hk

theorem truncates {β : ℕ → Band} {U : Ultrafilter ℕ} {r : ℕ → ℝ} {K s : ℝ}
    (h : Screens) (hr : Tendsto r (U : Filter ℕ) atTop)
    (hm : Tendsto (fun i => r i * Thermal.m (β i)) U (𝓝 0))
    {ι : Type} [Fintype ι] (Y Z : ι → Region) (hg : ∀ᶠ i in U, room Y Z r K s i) :
    Truncates β U (holes Y univ) := by
  intro ε hε
  obtain ⟨w, hw, hw', hs⟩ := h (ε/2) (half_pos hε)
  let c := (2 * |K| + 1) / w
  have hc : 0 < c := by unfold c; positivity
  have he : 2*K ≤ w*c := by
    unfold c
    rw [mul_div_cancel₀ _ hw.ne']
    linarith only [le_abs_self K]
  filter_upwards [(hs.scale hc).along hr hm, hr.eventually_ge_atTop 0, hg] with i hi hi₀ hgi
  refine tail (β i) hε (mul_nonneg hc.le hi₀) hw' ?_ hi
  intro j hj
  obtain ⟨k, _, hk⟩ := mem_biUnion.mp hj
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he hi₀)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hgi k).1 j hk) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Buffer
end
