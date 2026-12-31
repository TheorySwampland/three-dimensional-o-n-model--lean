module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Prefix.Witness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Prefix.Endpoint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Replacing a single inner report barely changes conditional means of exterior readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band (domain)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open scoped Classical

variable {X A B : Type} [Fintype X] [Nonempty X] {m n N k : ℕ} {b : Site → X → A} {c : Site → X → B}
    {p : Law (Word X N)} {h : box n ⊆ box N} {M D ε ρ : ℝ}
    {F G : Word X N → ℝ} {v : ↥(box N)}

theorem Barrier.reveal (hs : Barrier p b m h ε) (hv : v.val ∈ box m)
    (hk : 0 < k) (hρ : 0 ≤ ρ) (hε : ε ≤ ρ^k)
    (hM : 0 < M) (hf : ∀ x, |F x| ≤ M) (hF : Edge b n F) :
    Moment p k ((Fintype.card X:ℝ)*(2*M)*ρ)
      (fun x => expect p (fun z => (chart b z,z v)) F x - expect p (chart b) F x) := by
  have ho : (1:ℝ) ≤ Fintype.card X := by exact_mod_cast Fintype.card_pos
  refine Moment.of_scaled hk (by positivity) hρ ?_ ?_
  · intro x
    refine (abs_sub _ _).trans ((add_le_add (expect_bound _ _ hf x)
      (expect_bound _ _ hf x)).trans ?_)
    rw [← two_mul]
    exact le_mul_of_one_le_left (by positivity) ho
  have hc (a : X) : p.mean (fun x => |Balance.cov p (chart b) (fun z => output (fun y : Word X N => y v) z a) F x|) ≤
      1*(2*M)*ε :=
    hs.cov_mean zero_lt_one (fun x => by simp only [output]; split <;> simp)
      (fun x y e => by simp only [output,e v hv]) hM hf hF
  refine (witness_gain p (chart b) (fun z => z v) F hc).trans ?_
  rw [one_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_left hε (by positivity)

theorem Barrier.adjust (hs : Barrier p b m h ε) (ht : Barrier p c m h ε)
    (hv : v.val ∈ box m) (he : ∀ i, i ≠ v.val → ∀ x y, b i x = b i y ↔ c i x = c i y)
    (hk : 0 < k) (hρ : 0 ≤ ρ) (hε : ε ≤ ρ^k)
    (hM : 0 < M) (hf : ∀ x, |F x| ≤ M)
    (hF : ReadsOn (fun i : ↥(box N) => i.val ∉ domain n) F) :
    Moment p k ((8*(Fintype.card X:ℝ)*ρ)*M)
      (fun x => expect p (chart b) F x - expect p (chart c) F x) := by
  have ha : expect p (fun z => (chart b z,z v)) F = expect p (fun z => (chart c z,z v)) F := by
    rw [← Fibre.response_zero _ _ F,← Fibre.response_zero p (fun z => (chart c z,z v)) F]
    funext x
    refine response_same p ?_ _ _ _
    intro z
    simp only [Prod.mk.injEq]
    refine and_congr_left fun hz => ?_
    rw [funext_iff,funext_iff]
    refine forall_congr' fun i => ?_
    by_cases hi : i = v
    · simp [chart,hi,hz]
    exact he i.val (fun e => hi (Subtype.ext e)) _ _
  have hl := hs.reveal hv hk hρ hε hM hf (fun x y _ e => hF x y e)
  have hr := ht.reveal hv hk hρ hε hM hf (fun x y _ e => hF x y e)
  rw [ha] at hl
  refine ((hr.sub hl hk).mono (le_of_eq (by ring))).dom fun x => ?_
  simp only [sub_sub_sub_cancel_left,le_refl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
