module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Recover

/-! Inductively obtain analytic representatives. Only one lower
representative is needed for a velocity calculation at each order,
and the source and target bounds need not agree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc

open Letter.Period
open Magnetic.Germ (sample coordinates sample_zero)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue_read)
open MvPowerSeries

variable {ι Ω B : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {Z : ι → MvPowerSeries ι ℝ} (hz : ∀ i, constantCoeff (Z i) = 0)

def Realized (Z : ι → MvPowerSeries ι ℝ) (M : ℕ) (X : Ω → MvPowerSeries ι ℝ)
    (o : Table.Map Ω) : Prop :=
  ∃ x : (ι → ℝ) → Table.Map Ω, AnalyticAt ℝ x 0 ∧ x 0 = o ∧
    ∀ i, sample Z M (fun z => x z i) = reduce Z M (X i)

include hz in
theorem of_dot {X : Ω → MvPowerSeries ι ℝ} {o : Table.Map Ω}
    (hX : ∀ i, constantCoeff (X i) = o i) {M : ℕ}
    (hd : ∀ n < M, MeasuredDot Z X n) : Realized Z M X o := by
  obtain ⟨b,c,g,hg,he⟩ := coordinates Z M
  choose x hx using fun i => tabulated hz hX hd (c i)
  let y (z : ι → ℝ) := ∑ i : Fin b, g i z • x i
  have hy : AnalyticAt ℝ y 0 :=
    Finset.analyticAt_fun_sum _ fun i _ => (hg i).smul analyticAt_const
  have hs (t : Ω) : sample Z M (fun z => y z t) = reduce Z M (X t) := by
    have hu : Table.eval t ∘ y = fun z => ∑ i, g i z * (c i).read (reduce Z M (X t)) := by
      funext z
      simp only [Function.comp_apply,y,map_sum,map_smul,Table.eval_apply,hx,smul_eq_mul]
    change sample Z M (Table.eval t ∘ y) = _
    rw [hu,he]
  refine ⟨y,hy,Table.ext fun t => ?_,hs⟩
  have ha := congrArg (Separated.residue hz) (hs t)
  rw [sample_zero Z M hz,reduce,AlgHom.comp_apply,Separated.residue_project,residue_read,hX] at ha
  exact ha

variable {X : B → Ω → MvPowerSeries ι ℝ} {o : B → Table.Map Ω}
    (hX : ∀ b i, constantCoeff (X b i) = o b i)
    (h : ∀ n, (∀ b, Realized Z n (X b) (o b)) → ∀ b, MeasuredDot Z (X b) n)

include hz hX h

theorem all_dot (M : ℕ) (b : B) : MeasuredDot Z (X b) M := by
  induction M using Nat.strong_induction_on generalizing b with
  | ind M ih => exact h M (fun t => of_dot hz (hX t) (fun n hn => ih n hn t)) b

theorem realize (M : ℕ) (b : B) : Realized Z M (X b) (o b) :=
  of_dot hz (hX b) (fun n _ => all_dot hz hX h n b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc
end
