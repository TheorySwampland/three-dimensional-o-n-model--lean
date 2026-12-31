module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Average.Limit

/-! Averaging along one direction preserves previously obtained translation equalities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Seed

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (positive project fiber Hilbert)
open Recovery.Letter (Word)
open Meet.Restart
open Reflect (windowField)
open Reflect.Trial (Admissible payment)
open Real (exp log)
open scoped Classical Topology

open Reflect (partialField)
open Reflect.Trial (payment_mono payment_scale payment_sum)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {p : Letters A} {L M m n R N r k : ℕ} {c d D κ η : ℝ}
    {t : Tariff} {F : LocalArray A} {v : Site}

def line (F : LocalArray A) (e : Site) (n : ℕ) : LocalArray A :=
  blend (range (n+1)) fun j v => F (j • e + v)

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem line_diff (F : LocalArray A) (e v : Site) (n r : ℕ) (x : Word A r) :
    line F e n (e+v) r x - line F e n v r x =
      (F ((n+1) • e + v) r x - F v r x) / ((n+1:ℕ):ℝ) := by
  simp only [line,blend,card_range,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
    ← mul_sub,← sum_sub_distrib]
  rw [inv_mul_eq_div]
  have h := sum_range_sub (fun j : ℕ => F (j • e + v) r x) (n+1)
  simpa only [succ_nsmul,add_assoc,zero_smul,zero_add] using
    congrArg (fun a : ℝ => a / ((n+1:ℕ):ℝ)) h

def Fixed (F : LocalArray A) (S : Finset Site) : Prop :=
  ∀ s ∈ S, ∀ v : Site, F (s+v) = F v

theorem Valid.insert (hp : ∀ S x, 0 < entries p S x) (hk : 1 ≤ k) (hd : 0 < d)
    (h : Valid p t k d D F) {S : Finset Site} (hS : Fixed F S) (e : Site) :
    ∃ G, Valid p t k d D G ∧ Fixed G (insert e S) := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hv (n : ℕ) : Valid p t k d D (line F e n) :=
    Valid.blend (nonempty_range_iff.mpr (Nat.succ_ne_zero _)) hk (fun j _ => h.move (j • e))
  obtain ⟨G,hG,ht⟩ := compact u hp hk hd hv
  refine ⟨G,hG,fun s hs v => ?_⟩
  funext r x
  rcases mem_insert.mp hs with rfl | hs
  · let B := D / entries p (box r) x
    have hb (w : Site) : |F w r x| ≤ B := entry_bound hp hk hd (h.tail w) r x
    have hz : Tendsto (fun n : ℕ => (B+B) / ((n+1:ℕ):ℝ)) (u : Filter ℕ) (𝓝 0) :=
      ((tendsto_const_div_atTop_nhds_zero_nat (B+B)).comp (tendsto_add_atTop_nat 1)).mono_left hu
    apply sub_eq_zero.mp
    apply abs_nonpos_iff.mp
    refine le_of_tendsto_of_tendsto ((ht (s+v) r x).sub (ht v r x)).abs hz (.of_forall fun n => ?_)
    dsimp only
    rw [line_diff,abs_div,abs_of_nonneg (Nat.cast_nonneg (n+1) : (0:ℝ) ≤ ((n+1:ℕ):ℝ))]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hb _) (hb _))) (Nat.cast_nonneg _)
  · refine tendsto_nhds_unique (ht (s+v) r x) ((ht v r x).congr fun n => ?_)
    simp only [line,Seed.blend,Pi.smul_apply,Finset.sum_apply]
    have he (i : Site) : F (i+(s+v)) = F (i+v) := by rw [add_left_comm i s v,hS s hs]
    simp_rw [he]

/-- A common local potential on all translates, obtained from site-dependent predictions. -/
theorem Valid.average (hp : ∀ S x, 0 < entries p S x) (hk : 1 ≤ k) (hd : 0 < d)
    (h : Valid p t k d D F) :
    ∃ f, Trial.Whole p f t.M t.core t.start t.K t.k t.c ∧ Decays p k d D f := by
  have hS (S : Finset Site) : ∃ G, Valid p t k d D G ∧ Fixed G S := by
    induction S using Finset.induction_on with
    | empty => exact ⟨F,h,by simp [Fixed]⟩
    | @insert e S _ ih =>
      obtain ⟨G,hG,hf⟩ := ih
      exact hG.insert hp hk hd hf e
  choose Y hY hf using hS
  let u := Ultrafilter.of (atTop : Filter (Finset Site))
  have hu : (u : Filter (Finset Site)) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨G,hG,ht⟩ := compact u hp hk hd hY
  refine ⟨G 0,hG.whole fun v => ?_,hG.tail 0⟩
  funext r x
  refine tendsto_nhds_unique (ht v r x) ((ht 0 r x).congr' ?_)
  filter_upwards [(eventually_ge_atTop ({v} : Finset Site)).filter_mono hu] with S hSv
  have he := hf S v (hSv (mem_singleton_self v)) 0
  rw [add_zero] at he
  rw [he]

end Seed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
