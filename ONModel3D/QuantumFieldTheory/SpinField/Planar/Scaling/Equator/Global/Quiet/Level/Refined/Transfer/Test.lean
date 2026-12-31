module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transfer.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Blend.Conditional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The corrected form for one finite test is continuous along
the exterior approximation, and its price is bounded by the price
for all tests. No general continuity of a supremum is asserted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transfer

open Filter Real
open Read.Mix (direction norm_direction direction_unit)
open Quarter (Square)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M D A B F : VonNeumannAlgebra H} {Ω x y : H} {Y Z W : H →L[ℂ] H}
    {k C ε P : ℝ} {m n : ℕ} {f : H → ℝ}

open Form (Triple Domain information conditional test)
open Blend (fee Growth)
open Read.Mix (gain gain_unit gain_tendsto)
open Corner.Mix (reading_unit)
open scoped ENNReal

theorem matrix (hf : Factor F) : Matrices atTop (fun _ : ℕ => F) F := by
  refine ⟨fun _ => hf,fun _ => le_rfl,?_⟩
  intro x hx
  exact ⟨fun _ => x,‖x‖,fun _ => hx,fun _ => le_rfl,fun _ => ⟨tendsto_const_nhds,tendsto_const_nhds⟩⟩

theorem restrict (a : Triple D A B) (hf : Factor F) (hl : F ≤ B) : Triple D A F :=
  ⟨a.base,a.left,⟨_,matrix hf⟩,a.px,a.py.mono le_rfl hl,a.xy.mono le_rfl hl⟩

theorem test_eq (a : Triple D A F) (hf : Factor F) (hx : ‖x‖ = 1) :
    fee D A F Ω x = test F D (join D A) x Ω := by
  have hc : chargeAt x D (join D A) F = change x F D (join D A) :=
    tendsto_nhds_unique (a.base.arm_tendsto hx a.left (matrix hf) a.px a.py a.xy) tendsto_const_nhds
  have he := hf.mutual_mono hx (le_join_left D A) a.apart.symm
  rw [fee,conditional,test,information,direction_unit hx,hx,one_pow,one_mul,hc,change,
    ENNReal.toReal_ofReal (sub_nonneg.mpr he),gain_unit hx]

theorem reading {b : ℝ} {v : ℕ → H} (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1)
    (hv : ∀ n, ‖v n‖ = 1) (hp : ∀ n, Prepares M Ω (v n) b) (ht : Tendsto v atTop (𝓝 x))
    {D : VonNeumannAlgebra H} (hd : D ≤ M) :
    Tendsto (fun n => Corner.Mix.reading D (v n) Ω) atTop (𝓝 (Corner.Mix.reading D x Ω)) := by
  rw [reading_unit hx]
  have h := Dual.prepared_tendsto (M := D) hΩ hx ht
    (.of_forall fun n => ⟨hv n,(hp n).mono hd le_rfl⟩)
  exact h.congr fun n => (reading_unit (hv n) D Ω).symm

theorem stable (hΩ : ‖Ω‖ = 1) (a : Triple D A F) (hf : Factor F)
    (hi : join (join D A) F ≤ M) : Stable M Ω (fee D A F Ω) := by
  intro x v b hx hv hp ht
  have hc := gain_tendsto hf (le_join_left D A) a.apart.symm
    (norm_pos_iff.mp (zero_lt_one.trans_eq hx.symm)) ht
  have hl := (le_join_left ..).trans hi
  have hr : join D F ≤ M := (join_mono (le_join_left D A) (le_refl F)).trans hi
  have hu (P : VonNeumannAlgebra H) (hP : P ≤ M) := reading hΩ hx hv hp ht hP
  rw [test_eq a hf hx]
  refine ((((hc.add (hu _ hl)).add (hu _ hr)).sub (hu _ ((le_join_left ..).trans hl))).sub
    (hu _ hi)).congr fun n => ?_
  exact (test_eq a hf (hv n)).symm

variable [TopologicalSpace.SeparableSpace H]

theorem finite (h : Growth M Ω D A B P m) (a : Triple D A B)
    (hi : join (join D A) B ≤ M) (hf : Factor F) (hl : F ≤ B)
    (q : Square M Ω x C) (q' : Square M Ω y C) (v : Quarter.Even M Ω x y ε)
    (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hp : 0 ≤ P)
    (hC : 0 ≤ C) (hk : 4 ≤ k) (hc : C ≤ k) (hm : 2*((m+1:ℕ):ℝ) ≤ k)
    (he : 0 ≤ ε) (he' : ε+4*exp (-k) ≤ 1) :
    let f z := test F D (join D A) z Ω
    |f x + f y - 2*f Ω| ≤ error (P+8) (m+1) k ε := by
  let : Nontrivial H := ⟨Ω,0,norm_ne_zero_iff.mp (hΩ.trans_ne one_ne_zero)⟩
  have a' := restrict a hf hl
  have hi' : join (join D A) F ≤ M := (join_mono le_rfl hl).trans hi
  have h' : Growth M Ω D A F P m := fun s hs Y hY hn hu =>
    (chargeAt_mono _ _ _ hl).trans (h s hs Y hY hn hu)
  have hh := estimate (h'.polynomial hΩ hp hi') (h'.affine hΩ a' hi') (by positivity)
    (stable hΩ a' hf hi') q q' v hΩ hx hy hC hk hc hm he he'
  rwa [test_eq a' hf hx,test_eq a' hf hy,test_eq a' hf hΩ] at hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transfer
