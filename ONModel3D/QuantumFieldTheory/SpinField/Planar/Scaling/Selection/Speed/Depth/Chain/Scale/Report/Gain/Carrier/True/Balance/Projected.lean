module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Deliver
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Difference
import Mathlib.Tactic.Positivity

/-! Locate the finite bill on the output alphabet and compare it to
the localized exchange vector in the same moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report MeasureTheory StatisticalMechanics Reference
open Recovery.Letter (Sensor Word)
open Tier (Route coarse duo)
open Meet.Prefix (collect)
open Meet.Taylor (logChange)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {X W F C B : Type} [Fintype X] [Fintype W] [Fintype F] [Fintype C] [Fintype B]
    {L L' : ℕ} {P : Sensor F 0 L} {Q : Sensor F 0 L'} {D : Sensor X 0 L} {D' : Sensor X 0 L'}
    {a : X → F} {c : X → C} {b : X → B} {K : F → Law C} {T : C → B → ℝ}
    {ν : ProbabilityMeasure Ω} {V : Finset Site}

open Tier (Masks Stair earlier)
open Recovery.Letter.Restart (Repeated)
variable {κ δ : ℝ} {n k : ℕ}

open Tier (mix mix_in mix_out quot swapAt)
open Real (log exp)
open Recovery.Layer.Band (domain)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open scoped ProbabilityTheory

variable [Nonempty F] [Nonempty C] [MeasurableSpace F] [MeasurableSingletonClass F]
    [MeasurableSpace C] [MeasurableSingletonClass C] {R : Sensor C 0 L}

open Meet.Reading (Hilbert)
open Tier (drop exch Slim lo Glides)
open NonGaussian

variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty X]
    {O : Sensor B 0 L} {p : Letters B} {d d' A A' M : ℝ}

abbrev NormLE {B : Type} [MeasurableSpace B] (p : Letters B) (k : ℕ) (A : ℝ) (Z : Hilbert p) :=
  MemLp Z k p.toMeasure ∧ lpNorm Z k p.toMeasure ≤ A

def expense (ν : ProbabilityMeasure Ω) (p : Letters B) (D : Sensor X 0 L) (O : Sensor B 0 L)
    (b : X → B) (f : Payment X) (n : ℕ) : Hilbert p :=
  (Hilbert.tests p).expand (box n) (delivered ν D O b (box n) (f (box n) 0))

omit [Nonempty X] [Nonempty B] in
theorem expense_add (h : Reads D O b) (p : Letters B) (ν : ProbabilityMeasure Ω)
    (f g : Payment X) (n : ℕ) :
    expense ν p D O b (f+g) n = expense ν p D O b f n + expense ν p D O b g n := by
  unfold expense
  have he : delivered ν D O b (box n) ((f+g) (box n) 0) =
      delivered ν D O b (box n) (f (box n) 0) + delivered ν D O b (box n) (g (box n) 0) :=
    funext ((h.image ν (box n)).post_add _ _)
  rw [he]
  simp only [Meet.Reading.Tests.expand,Pi.add_apply,add_smul,sum_add_distrib]

theorem projected (s : Stair ν p P K O (fun z => T z.2) κ δ) (h : Grade D P K T a c b)
    (hk : 0 < k) (hn : 16 ≤ n) (hM : 0 ≤ M)
    (he : (∫ σ, ∑ x : Word (F × C) n, (duo P K).weight x σ *
      |difference ν P (coarse P K) x σ|^k ∂ν.toMeasure) ≤ M^k) :
    NormLE p k M (lo s.report.entries_pos n (exch s (domain n)) -
      expense ν p D O b (fee ν P K a c) n) := by
  let G := swapAt P (coarse P K) (domain n) 0
  let H := onWord (bill ν P (coarse P K) (box n) 0)
  let J := fun z : F × C => T z.2
  let E := fun w σ => G w σ - H w σ
  have hz : (0:Site) ∈ domain n := by simp [domain,box,Fintype.mem_piFinset]
  have ht : domain n ⊆ box (n-4) := subset_rfl
  have hi : n-4+1 ≤ n := by omega
  have hg : Local n G :=
    (Tier.centered_swap s.report.positive s.report.one s.fine s.rough ht 0).toLocal.mono hi
  have hh : Local n H := onWord_local _
  have hl : Local n E := hg.sub hh
  have hdrop : drop D O (output b) n (onWord (fee ν P K a c (box n) 0)) =
      drop (duo P K) O J n H := h.record hh
  have hx : expense ν p D O b (fee ν P K a c) n =
      lo s.report.entries_pos n (s.report.vector (drop (duo P K) O J n H)) := by
    rw [expense,delivered_mean,hdrop]
    exact (s.report.localize_vector (Tier.drop_local s.under hh)).symm
  have hlift : lo s.report.entries_pos n (exch s (domain n)) -
      expense ν p D O b (fee ν P K a c) n =
      lo s.report.entries_pos n (s.report.vector (drop (duo P K) O J n E)) := by
    rw [hx,Tier.exch_eq s hz ht hi,← map_sub]
    unfold E
    rw [Tier.drop_sub,s.report.vector_sub (Tier.drop_local s.under hg) (Tier.drop_local s.under hh)]
  rw [hlift]
  have hv := s.report.vector_moment (Tier.drop_local s.under hl) hk
  refine lp_localize s.report.entries_pos hk (box n) ⟨hv.1,?_⟩
  refine (pow_le_pow_iff_left₀ lpNorm_nonneg hM hk.ne').mp (hv.2.trans ?_)
  refine (Tier.drop_moment s.under hl k).trans ?_
  simpa only [E,G,H,onWord,restrict_extend,difference] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
