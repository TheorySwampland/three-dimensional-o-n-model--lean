module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Insert.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Select the length determined by a relative period. Outside the exact image the selecting coefficient is zero, with no restriction on the time or on the order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Insert

open Filter Finset Network
open Network.Flow (Frame Wide Hulled)
open Real (exp log)
open scoped Topology Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5100

variable {κ ι : Type} [MeasurableSpace ι] {F : Frame κ}
variable {δ ε ρ : ℝ}
open Time (Margin)

theorem measurable_coordinates (F : Frame κ) (ι : Type) [MeasurableSpace ι] :
    Measurable (fun b : Slot ι => (phase F b.2.2.1,b.2.1)) := by
  have ht : Measurable (fun b : Slot ι => b.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  exact (F.measurable_octave.comp (measurable_subtypeVal.comp (measurable_snd.comp
    (measurable_snd.comp ht)))).prodMk (measurable_fst.comp measurable_snd)

theorem measurable_pick (F : Frame κ) (ι : Type) [MeasurableSpace ι] :
    Measurable (pick F (ι := ι)) :=
  measurable_fst.prodMk (((measurable_of_countable
    (fun p : ℤ × ℤ => Time.back F.long p.1 p.2)).comp
      (measurable_coordinates F ι)).prodMk (measurable_snd.comp measurable_snd))

theorem measurable_weight (F : Frame κ) (ι : Type) [MeasurableSpace ι] (δ ρ ε : ℝ) :
    Measurable (weight F δ ρ ε (ι := ι)) :=
  (measurable_pay F ρ ε ι).mul ((measurable_of_countable
    (fun p : ℤ × ℤ => Time.price F.long (Time.discount F δ) p.1 p.2)).comp
      (measurable_coordinates F ι))

theorem select (h : Margin F δ) (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ L : Table.Map (Face ι) →L[ℝ] Table.Map (Slot ι),
      ∀ x b, L x b = (weight F δ ρ ε b / exp (-(η * cost F (pick F b)))) * x (pick F b) := by
  obtain ⟨η,hη,hh⟩ := margin (ι := ι) h hρ hε
  have hm : Measurable (fun b : Slot ι => weight F δ ρ ε b / exp (-(η * cost F (pick F b)))) :=
    (measurable_weight F ι δ ρ ε).div
      ((measurable_const (a := η)).mul ((measurable_cost F ι).comp (measurable_pick F ι))).neg.exp
  have hc : 0 ≤ 3/2 * exp η := by positivity
  have hb (b : Slot ι) : |weight F δ ρ ε b / exp (-(η * cost F (pick F b)))| ≤ 3/2 * exp η := by
    rw [abs_div,abs_of_pos (Real.exp_pos _),div_le_iff₀ (Real.exp_pos _)]
    exact hh b
  exact ⟨η,hη,Flow.pullback (pick F) (measurable_pick F ι) _ hm hc hb,fun _ _ => rfl⟩

omit [MeasurableSpace ι] in
theorem inactive (F : Frame κ) (a j : ℤ) (p : Hulled) (i : ι) (h : ¬ active F p j) :
    weight F δ ρ ε (a,j,p,i) = 0 := by
  unfold active step at h
  simp only [weight,Time.price,ite_eq_right h,mul_zero]

theorem step_le (F : Frame κ) (p : Hulled) (j : ℤ) (h : active F p j) :
    step F p j ≤ (phase F p).natAbs + j.natAbs := by
  have he : phase F p - j = (↑(F.long * (step F p j+1)) : ℤ) := by
    unfold active Time.index at h
    omega
  have hu := Int.natAbs_sub_le (phase F p) j
  rw [he,Int.natAbs_natCast] at hu
  exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero F.long_pos)).trans hu)

theorem visible (F : Frame κ) (ι : Type) (B : ℝ) :
    ∃ D : ℝ, ∀ y : ℝ, 1 ≤ y → ∀ (a j : ℤ) (p : Hulled) (i : ι), |(a:ℝ)| ≤ B*y →
      |(j:ℝ)| ≤ B*y → Time.extent F p ≤ B*y → active F p j →
      cost F (pick F (a,j,p,i)) ≤ D*y := by
  have h₁ := Real.log_pos F.period_gt
  refine ⟨2+3*B+B/log F.period,?_⟩
  intro y hy a j p i ha hj hp he
  have h := Time.octave_cost F 0 p.2.2.val
  simp only [Nat.cast_zero,sub_zero,zero_add,one_mul] at h
  have hh : |(phase F p:ℝ)| ≤ (B/log F.period)*y + 1 := by
    apply le_of_mul_le_mul_right _ h₁
    rw [add_mul,mul_right_comm (_ / _),div_mul_cancel₀ _ h₁.ne',one_mul]
    exact h.trans (add_le_add ((Time.fits_pad F p.1 p.2).trans hp) le_rfl)
  have ht : (step F p j:ℝ) ≤ ((phase F p).natAbs + j.natAbs : ℕ) := Nat.cast_le.mpr (step_le F p j he)
  rw [Nat.cast_add,Nat.cast_natAbs,Nat.cast_natAbs,Int.cast_abs,Int.cast_abs] at ht
  change 1 + |(a:ℝ)| + Time.extent F p + (step F p j:ℝ) ≤ _
  linarith only [ha,hj,hp,hy,hh,ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Insert
end
