module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Layer
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining.Outside

/-! Interchange the two half spaces through the cut. Under square
resampling, transposing the kernel exchanges the two orientations
exactly. Therefore the initial datum on the next plane can be read
directly from the zero-time vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical

open NonGaussian (betaChi)
open CenterPlane (boxMirror_side weight_stitch observed observed_le observed_mono)
open Stiffness.Markov (reindex mirror)
open Transfer (plane)
open Wall (vacuum predict)
open scoped InnerProductSpace ProbabilityTheory

def transpose {I : Type} (K : Kernel I) : Kernel I where
  value z := K.value z.swap
  continuous := K.continuous.comp continuous_swap
  positive z := K.positive z.swap

open FixedCenter.Large.Projection (lift inner_lift)

/-- The same kernel transposition is the Hilbert space adjoint.
This identifies the vacuum leg without any choice of representatives. -/
theorem Implements.transpose {I : Type} [Fintype I] {K : Kernel I}
    {T : Plane I →L[ℝ] Plane I} (h : Implements K T) :
    Implements (Positive.transpose K) (ContinuousLinearMap.adjoint T) := by
  intro f
  let u : Test I := ⟨(Positive.transpose K).act f,
    (Positive.transpose K).cont_act f.continuous⟩
  have he : ∀ v : Plane I,
      ⟪ContinuousLinearMap.adjoint T (lift f),v⟫_ℝ = ⟪lift u,v⟫_ℝ := by
    intro v
    refine dense.induction_on (p := fun w =>
      ⟪ContinuousLinearMap.adjoint T (lift f),w⟫_ℝ = ⟪lift u,w⟫_ℝ)
      v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro g
    rw [ContinuousLinearMap.adjoint_inner_left,h g,inner_lift,inner_lift]
    change (∫ x, f x * K.act g x ∂prior I) =
      ∫ y, (Positive.transpose K).act f y * g y ∂prior I
    let F (x y : Config I) := f x * (K.value (x,y) * g y)
    have hf : Continuous (uncurry F) :=
      (f.continuous.comp continuous_fst).mul (K.continuous.mul (g.continuous.comp continuous_snd))
    refine Eq.trans ?_ ((swap (f := F) hf).trans ?_)
    · refine integral_congr_ae (.of_forall fun x => ?_)
      exact (integral_const_mul (f x) (fun y => K.value (x,y) * g y)).symm
    · refine integral_congr_ae (.of_forall fun y => ?_)
      dsimp only [Kernel.act]
      rw [← integral_mul_const]
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only [F,Positive.transpose,Prod.swap]
      ring
  exact ext_inner_right ℝ he

namespace Opposite

variable {h : ℕ}

def reverse : Wall.Observable → Wall.Observable := fun X => X.comp (reindex (mirror 2 0))

private theorem stitch_self {I : Type} (m : Critical.Mirror I) (σ : Config I) :
    m.stitch σ (fun x => σ x.val) (fun x => σ (m.flip x.val)) = σ := by
  funext x
  by_cases hp : x ∈ m.side
  · exact m.stitch_pos _ _ _ hp
  by_cases hn : m.flip x ∈ m.side
  · rw [m.stitch_neg _ _ _ hn]
    exact congrArg σ (m.twice x)
  exact m.stitch_wall _ _ _ hp hn

private theorem split_energy (σ : Config ↥(box (4*(2*h)))) :
    amplitude (cube h) (energy h) σ * amplitude (cube h) (energy h) (σ ∘ (cube h).flip) =
      energy h σ := by
  have hh : ∀ η ζ : Config ↥(cube h).side,
      amplitude (cube h) (energy h) ((cube h).stitch σ η ζ) *
        amplitude (cube h) (energy h) ((cube h).stitch σ η ζ ∘ (cube h).flip) =
      energy h ((cube h).stitch σ η ζ) := by
    obtain ⟨G,hG⟩ := weight_stitch 2 (4*(2*h)) betaChi σ
    have ht (η ζ : Config ↥(cube h).side) :
        energy h ((cube h).stitch σ η ζ) = G η * G ζ := hG η ζ
    intro η ζ
    rw [(cube h).stitch_flip,amplitude,amplitude,fold_stitch,fold_stitch]
    apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (energy_pos _ _).le).mp
    rw [mul_pow,Real.sq_sqrt (energy_pos _ _).le,Real.sq_sqrt (energy_pos _ _).le,ht,ht,ht]
    ring
  rw [← stitch_self (cube h) σ]
  exact hh _ _

def turn := reindex (N := 2) (mirror 2 0)

theorem turn_fill (σ : SpinConfiguration 2) (x : Config ↥(square h)) :
    turn (fillRegion (square h) σ x) = fillRegion (square h) (turn σ) x := by
  funext z
  by_cases hz : z ∈ square h
  · have ht := Stiffness.Markov.mirror_level (i := 2) (c := 0) (x := z)
      (Finset.mem_filter.mp hz).2
    change fillRegion (square h) σ x (mirror 2 0 z) = _
    rw [ht,fillRegion,fillRegion,dite_eq_left hz,dite_eq_left hz]
  have hy : mirror 2 0 z ∉ square h := by
    intro h'
    have ht := Stiffness.Markov.mirror_level (i := 2) (c := 0) (x := mirror 2 0 z)
      (Finset.mem_filter.mp h').2
    exact hz (((mirror 2 0).injective ht) ▸ h')
  change fillRegion (square h) σ x (mirror 2 0 z) = _
  rw [fillRegion,fillRegion,dite_eq_right hy,dite_eq_right hz]
  rfl

def entire (σ : SpinConfiguration 2) (x : Config ↥(square h)) :=
  energy h (project h (fillRegion (square h) σ x))

theorem product (σ : SpinConfiguration 2) (x : Config ↥(square h)) :
    Square.column h σ x * Square.column h (turn σ) x = entire σ x := by
  have he : (project h (fillRegion (square h) σ x) ∘ (cube h).flip) =
      project h (fillRegion (square h) (turn σ) x) := by
    rw [← turn_fill]
    rfl
  have hf := split_energy (h := h) (project h (fillRegion (square h) σ x))
  rw [he,project_fill,project_fill] at hf
  unfold entire
  rw [project_fill]
  exact hf

private theorem outside (σ : SpinConfiguration 2) {z : Site} (hz : z ∉ square h)
    (x y : Config ↥(square h)) :
    field (box (4*(2*h))) 0 (project h (fillRegion (square h) σ x)) z =
      field (box (4*(2*h))) 0 (project h (fillRegion (square h) σ y)) z := by
  by_cases hm : z ∈ box (4*(2*h))
  · rw [field,field,dite_eq_left hm,dite_eq_left hm]
    simp only [project,fillRegion,dite_eq_right hz]
  · simp only [field,dite_eq_right hm]

private theorem density_ratio (hh : 1 ≤ h) (σ : SpinConfiguration 2)
    (x y : Config ↥(square h)) :
    Square.density h σ x / Square.density h σ y = entire σ x / entire σ y := by
  let E (v : Config ↥(square h)) (f : LatticeBond) :=
    ⟪field (box (4*(2*h))) 0 (project h (fillRegion (square h) σ v)) f.1,
      field (box (4*(2*h))) 0 (project h (fillRegion (square h) σ v)) (target f)⟫_ℝ
  have he (v : Config ↥(square h)) :
      entire σ v = Real.exp (betaChi * ∑ f ∈ incidentBonds (box (4*(2*h))), E v f) := rfl
  have hs : square h ⊆ box h := Finset.filter_subset _ _
  have hn : neighborhood (box h) ⊆ box (4*(2*h)) :=
    (Critical.Activation.neighborhood_box h).trans
      (Critical.Cut.box_subset (by omega : h+1 ≤ 4*(2*h)))
  have hd (v : Config ↥(square h)) :
      Square.density h σ v = Real.exp (betaChi * ∑ f ∈ incidentBonds (square h), E v f) := by
    change QFTModel.ONModel3D.weight betaChi (square h) (fun z => (σ z).val) v = _
    rw [weight_fill]
    refine congrArg Real.exp (congrArg (betaChi * ·) (Finset.sum_congr rfl fun f hf => ?_))
    have hp := hn (endpoints_mem (incident_mono hs hf)).1
    have hq := hn (endpoints_mem (incident_mono hs hf)).2
    dsimp only [E]
    rw [field,field,dite_eq_left hp,dite_eq_left hq]
    rfl
  rw [hd,hd,he,he,← Real.exp_sub,← Real.exp_sub,← mul_sub,← mul_sub,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine congrArg Real.exp (congrArg (betaChi * ·)
    (Finset.sum_subset (incident_mono (hs.trans
      (Critical.Cut.box_subset (by omega : h ≤ 4*(2*h))))) ?_))
  intro f _ hf
  have ho := not_or.mp (mt mem_incident.mpr hf)
  dsimp only [E]
  rw [outside σ ho.1 x y,outside σ ho.2 x y,sub_self]

theorem cross (hh : 1 ≤ h) (σ : SpinConfiguration 2) (x y : Config ↥(square h)) :
    Square.column h σ y * Square.density h σ x / Square.column h σ x =
      Square.column h (turn σ) x * Square.density h σ y / Square.column h (turn σ) y := by
  have h₁ : 0 < Square.density h σ y := Real.exp_pos _
  have h₂ := Square.column_pos h (turn σ) y
  have h₃ := Square.column_pos h σ x
  have h₄ := Square.column_pos h σ y
  have he := density_ratio hh σ x y
  rw [← product,← product] at he
  field_simp at he ⊢
  linarith only [he]

theorem predict_transpose (hh : 1 ≤ h) (K : Kernel ↥(square h)) :
    predict (square h) (read h K) = predict (square h) (reverse (read h (transpose K))) := by
  refine ContinuousMap.ext fun σ => ?_
  let A := Square.column h σ
  let C := Square.density h σ
  let F (x y : Config ↥(square h)) := K.value (x,y) * (A y * C x / A x)
  have hf : Continuous (uncurry F) := K.continuous.mul
    (((A.continuous.comp continuous_snd).mul (C.continuous.comp continuous_fst)).div
      (A.continuous.comp continuous_fst) (fun z => (Square.column_pos h σ z.1).ne'))
  change (∫ x, read h K (fillRegion (square h) σ x) * C x ∂prior ↥(square h)) /
      Square.mass h σ =
    (∫ y, read h (transpose K) (turn (fillRegion (square h) σ y)) * C y
      ∂prior ↥(square h)) / Square.mass h σ
  refine congrArg (· / Square.mass h σ) (Eq.trans ?_ ((swap (f := F) hf).trans ?_))
  · refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [Square.read_fill,Kernel.act,← integral_div,← integral_mul_const]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only [F,A]
    ring
  · refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only
    rw [turn_fill,Square.read_fill,Kernel.act,← integral_div,← integral_mul_const]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only [F,A,C,transpose,Prod.swap]
    rw [cross hh]
    ring

private theorem folds {σ τ : Config ↥(box (4*(2*h)))}
    (he : ∀ x : ↥(box (4*(2*h))), 0 ≤ x.val 2 → σ x = τ x) :
    fold (cube h) σ = fold (cube h) τ := by
  funext x
  have hf : ((cube h).flip x).val 2 = -x.val 2 := by
    change mirror 2 0 x.val 2 = _
    rw [Stiffness.Markov.mirror_apply]
    omega
  unfold fold
  split
  · rename_i hx
    exact he _ ((boxMirror_side _ _ _).mp hx).le
  · rename_i hx
    exact he x (by have := not_lt.mp (mt (boxMirror_side _ _ _).mpr hx); omega)

theorem before (K : Kernel ↥(square h)) :
    DependsOn (reverse (read h K)) (Stiffness.Markov.lower 2 0) := by
  intro σ τ e
  let s := project h (turn σ)
  let t := project h (turn τ)
  have hst (x : ↥(box (4*(2*h)))) (hx : 0 ≤ x.val 2) : s x = t x := by
    refine e (mirror 2 0 x.val) ?_
    change mirror 2 0 x.val 2 ≤ 0
    rw [Stiffness.Markov.mirror_apply]
    omega
  have ha (x : Config ↥(square h)) :
      fold (cube h) (overwrite (embed h) s x) = fold (cube h) (overwrite (embed h) t x) := by
    refine folds fun z hz => ?_
    by_cases h' : z ∈ Set.range (embed h)
    · obtain ⟨u,rfl⟩ := h'
      rw [overwrite_at,overwrite_at]
    · rw [overwrite_outside _ _ _ h',overwrite_outside _ _ _ h',hst _ hz]
  have hu : s ∘ embed h = t ∘ embed h :=
    funext fun x => hst _ (Finset.mem_filter.mp x.property).2.ge
  change cut (cube h) (embed h) (energy h) K s = cut (cube h) (embed h) (energy h) K t
  simp only [cut,amplitude,folds hst,ha,hu]

theorem initial (hh : 1 ≤ h) {K : Kernel ↥(square h)} {T : Square.Map h}
    (hT : Implements K T) :
    Stiffness.Markov.given Transfer.law (plane 1) (Square.wall T) =ᵐ[vacuum]
      Stiffness.Markov.given Transfer.law (plane 1)
        (Stiffness.Markov.given Transfer.law (plane 0) (read h (transpose K))) := by
  let Y := reverse (read h (transpose K))
  have hsub : plane 1 ⊆ (square h : Set Site)ᶜ := by
    intro x hx h'
    have he := (Finset.mem_filter.mp h').2
    change x 2 = ↑(1:ℕ) at hx
    omega
  have he : ⇑(Square.wall T) =ᵐ[vacuum] vacuum[⇑Y | observed 2 (square h : Set Site)ᶜ] := by
    rw [← Square.prediction_eq hT,predict_transpose hh K]
    exact Critical.Tail.Joining.resample_condExp (XY.freeState_gibbs betaChi) _ _
  have hy : Stiffness.Markov.given Transfer.law (plane 0) Y =ᵐ[vacuum]
      Stiffness.Markov.given Transfer.law (plane 0) (read h (transpose K)) :=
    Stiffness.Markov.given_mirror NonGaussian.Threshold.betaChi_pos Transfer.phase
      (Wall.integrable (read h (transpose K)))
  refine (condExp_congr_ae he).trans ?_
  refine (condExp_condExp_of_le (observed_mono hsub) (observed_le 2 _)).trans ?_
  exact (Transfer.forward (p := 0) (before (transpose K))).trans (condExp_congr_ae hy)

theorem slit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : H →L[ℝ] H} (A : Transfer.Plane L) {x : H} (hh : 1 ≤ h)
    {K : Kernel ↥(square h)} {T : Square.Map h} (hT : Implements K T)
    (hx : Stiffness.Markov.given Transfer.law (plane 0) (read h (transpose K)) =ᵐ[vacuum] A.value x) :
    Stiffness.Markov.given Transfer.law (plane 1) (Square.wall T) =ᵐ[vacuum]
      Transfer.atPlane 1 (A.value (L x)) :=
  (initial hh hT).trans ((condExp_congr_ae hx).trans (A.step x))

end Opposite
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
