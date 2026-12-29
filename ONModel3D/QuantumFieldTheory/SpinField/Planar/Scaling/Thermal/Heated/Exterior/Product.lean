module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Seminorm

/-! A finite replacement bound for separated observations. Each
factor is changed in its own prediction norm before taking the
product. No power of the pointwise amplitude enters this estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open Critical Filter Finset MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open QFTInfra.Lattice.MaximalCorrelation (translate)
open Dose.Prediction (Clear)

variable {I : Type} [Fintype I] [DecidableEq I]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : I → Site}
    {r : ℕ} {F G : I → Observable} {B C ε : ℝ}

def Local (r : ℕ) (F : Observable) : Prop :=
  IsBoundedObservable F ∧ DependsOn F (box (max 1 r) : Set Site)

def moment (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : I → Site) (F : I → Observable) :=
  ∫ σ, ∏ i, F i (translate (z i) σ) ∂ν.toMeasure

variable {A D : Observable}

theorem Local.sub (h : Local r A) (g : Local r D) : Local r (A-D) := by
  obtain ⟨⟨hm,B,hB⟩,hd⟩ := h
  obtain ⟨⟨hn,C,hC⟩,he⟩ := g
  exact ⟨⟨hm.sub hn,B+C,fun σ => (abs_sub _ _).trans (add_le_add (hB σ) (hC σ))⟩,
    fun _ _ hs => congrArg₂ (· - ·) (hd hs) (he hs)⟩

variable (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C)
    (hc : Cost betaChi (box (4*r)) (box r) (cubeWall (4*r)) C)
    (hz : Clear z (fun _ => r) univ)
    (hF : ∀ i, Local r (F i)) (hG : ∀ i, Local r (G i))
    (hB : 0 < B) (hε : 0 < ε)

include hν hC hc hz hF hG hB hε

private theorem change_leg (j : I) (hfg : ∀ i, i ≠ j → F i = G i)
    (hb : ∀ i, prediction (F i) r ≤ B)
    (he : prediction (F j - G j) r ≤ ε) :
    |moment ν z F - moment ν z G| ≤ C * ε * (C * B) ^ (Fintype.card I - 1) := by
  let H (i : I) := if i = j then F i - G i else F i
  let Y (i : I) := if i = j then C * ε else C * B
  have hl (i) : Local r (H i) := by
    unfold H
    split
    · exact (hF i).sub (hG i)
    · exact hF i
  have ha (i) : C * prediction (H i) r ≤ Y i := by
    by_cases hi : i = j
    · subst i
      simpa only [H,Y,ite_true] using mul_le_mul_of_nonneg_left he hC.le
    simpa only [H,Y,ite_eq_right hi] using mul_le_mul_of_nonneg_left (hb i) hC.le
  have hh : |moment ν z H| ≤ ∏ i, Y i :=
    Dose.Prediction.product hν hC (fun _ _ => hc) hz (fun i => (hl i).1)
      (fun i => (hl i).2) (fun i => by unfold Y; split <;> positivity)
      (fun i _ => ha i) (fun i hi => (hi (mem_univ i)).elim)
  have hp : (∏ i, Y i) = C * ε * (C * B) ^ (Fintype.card I - 1) := by
    rw [← mul_prod_erase _ _ (mem_univ j)]
    have hv := card_erase_of_mem (mem_univ j)
    rw [card_univ] at hv
    rw [show Y j = C*ε from ite_eq_left rfl,← hv,← prod_const]
    exact congrArg (_ * ·) (prod_congr rfl fun i hi => ite_eq_right (mem_erase.mp hi).1)
  rw [hp] at hh
  have ht (K : I → Observable) (hK : ∀ i, Local r (K i)) :
      Integrable (fun σ => ∏ i, K i (translate (z i) σ)) ν.toMeasure :=
    (IsBoundedObservable.prod _ fun i => (hK i).1.translate _).integrable ν
  rw [moment,moment,← integral_sub (ht F hF) (ht G hG)]
  refine le_trans (le_of_eq (congrArg abs (integral_congr_ae (ae_of_all _ fun σ => ?_)))) hh
  dsimp only
  rw [← mul_prod_erase _ (fun i => F i (translate (z i) σ)) (mem_univ j),
    ← mul_prod_erase _ (fun i => G i (translate (z i) σ)) (mem_univ j),
    ← mul_prod_erase _ (fun i => H i (translate (z i) σ)) (mem_univ j)]
  have h₁ : (∏ i ∈ univ.erase j, G i (translate (z i) σ)) =
      ∏ i ∈ univ.erase j, F i (translate (z i) σ) :=
    prod_congr rfl fun i hi => by rw [hfg i (mem_erase.mp hi).1]
  have h₂ : (∏ i ∈ univ.erase j, H i (translate (z i) σ)) =
      ∏ i ∈ univ.erase j, F i (translate (z i) σ) :=
    prod_congr rfl fun i hi => congrFun
      (show H i = F i from ite_eq_right (mem_erase.mp hi).1) _
  rw [h₁,h₂,← sub_mul,show H j = F j - G j from ite_eq_left rfl,Pi.sub_apply]

theorem replace (hb : ∀ i, prediction (F i) r ≤ B)
    (he : ∀ i, prediction (F i - G i) r ≤ ε) :
    |moment ν z F - moment ν z G| ≤ Fintype.card I *
      (C * ε * (C * (B+ε)) ^ (Fintype.card I - 1)) := by
  have hg (i) : prediction (G i) r ≤ B+ε := by
    have hd := (hF i).sub (hG i)
    have hl := (abs_le.mp (abs_prediction_add_sub_le (hG i).1.1 hd.1 r)).1
    rw [add_sub_cancel] at hl
    linarith only [hl,hb i,he i]
  let V (s : Finset I) (i : I) := if i ∈ s then G i else F i
  have hv (s i) : Local r (V s i) := by
    unfold V
    split <;> first | exact hF _ | exact hG _
  suffices ∀ s : Finset I, |moment ν z F - moment ν z (V s)| ≤ s.card *
      (C * ε * (C * (B+ε)) ^ (Fintype.card I - 1)) by
    simpa only [V,mem_univ,ite_true,card_univ] using this univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp [V]
  | @insert i s hs ih =>
    rw [card_insert_of_notMem hs,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine (abs_sub_le _ _ _).trans (add_le_add ih ?_)
    refine change_leg hν hC hc hz (hv s) (hv _) (add_pos hB hε) hε i ?_ ?_ ?_
    · intro j hj
      simp [V,hj]
    · intro j
      unfold V
      split
      · exact hg _
      exact (hb j).trans (le_add_of_nonneg_right hε.le)
    simpa [V,hs] using he i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
end
