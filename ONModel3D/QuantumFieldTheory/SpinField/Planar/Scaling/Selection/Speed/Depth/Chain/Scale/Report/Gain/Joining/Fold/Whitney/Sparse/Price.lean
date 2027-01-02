module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Scope

/-! Each finite sparse marginal has arbitrarily small exponential loss on the original visit window, uniformly in its position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer

open Critical Reference Finset Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Trace (Path)
open Magnetic.Word.Survey (Sensed)
open Magnetic.Word.Cluster (rings)
open scoped Classical

variable {A I : Type} [Fintype A] [Fintype I] {m B j n : ℕ}
    {K : Channel (width m) A} {S : Finset Site} {i : ℤ}

open Meet (PositiveScale window depth)
open Real (exp)

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X}
    {l : Filter ℕ} {w A₀ : ℕ → ℝ} {T : ℕ → ℕ} {z : ℕ → ℤ → Letters A} {ε : ℝ}

theorem sparse_price (hw : PositiveScale l w) (hT : Meet.Weight.Room l w A₀ T)
    (hu : Trace.Source l T K z U) (hm : 1 ≤ m) (hc : Meet.Mixing.Interior K)
    (B q k P : ℕ) (hε : 0 < ε) :
    ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*Meet.window w s →
      ∀ S ⊆ box ⌈exp (B*Meet.window w s)⌉₊, (S.card:ℝ) ≤ Meet.window w s^q →
      ∀ {I : Type} [Fintype I] (F : (↥S → A) → I → ℝ), Survey.privateLaw F →
      ∀ x, ‖x‖ ≤ 1 → Survey.sparseCost F U s i x k P ≤ exp (ε*Meet.window w s) := by
  obtain ⟨C,hC,h⟩ := cover hm hc q
  have hj := Observation.top hw (Nat.succ_pos B)
  have ht := space hw hw hT (.of_forall fun _ => le_rfl) (B+1)
  let r := ((B+1:ℕ):ℝ)+1
  have hr : 0 < r := by unfold r; positivity
  have ha := hu.cost le_rfl hj ht k P C hC _ (div_pos hε hr)
  filter_upwards [hw.large,hw.upper_depth (B+1),Observation.lower hw (Nat.succ_pos B),
    hj.eventually h,ha] with s hs he hu' h₀ hc₀ i hi S hS hcard I _ F hf x hx
  have hn : B*Meet.window w s ≤ (depth w (B+1) s:ℝ) :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ B))
      (zero_le_one.trans hs)).trans (Meet.lower_depth ..)
  have h₁ : S.card ≤ depth w (B+1) s ^ q := by
    exact_mod_cast hcard.trans (pow_le_pow_left₀ (zero_le_one.trans hs) hu' q)
  have h₂ : Sensed K S.card 0 F := by
    rw [Sensed]
    exact ⟨S,Subset.rfl,le_rfl,F,hf,rfl⟩
  obtain ⟨t,ht',D,hD,hp⟩ := h₀ i (Nat.cast_le.mp (hi.trans hn)) S
    (hS.trans (Critical.Cut.box_subset (Nat.ceil_mono (Real.exp_le_exp.mpr hn)))) F 0
    (Nat.zero_le _) _ h₁ h₂
  rw [← hD]
  refine (hc₀ t ht' i D hp x hx).trans (Real.exp_le_exp.mpr ?_)
  exact (mul_le_mul_of_nonneg_left he (div_pos hε hr).le).trans_eq
    (by rw [← mul_assoc,div_mul_cancel₀ _ hr.ne'])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer
end
