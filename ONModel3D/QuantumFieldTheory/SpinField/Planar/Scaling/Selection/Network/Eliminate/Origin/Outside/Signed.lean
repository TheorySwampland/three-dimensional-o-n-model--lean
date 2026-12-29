module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Deletion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Genuine
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Project
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Norm
import Mathlib.Tactic.Linarith

/-! A bounded signed wall reading is a scaled difference of two positive
readings. The identity passes through conditioning and the physical realization. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside

open Filter MeasureTheory NonGaussian StatisticalMechanics Stress.Fixed
open Stiffness.Markov (reindex)
open Recovery.Plane (face)
open Equator.Loop.Time Equator.Loop.Time.Light

local notation "Ω" => SpinConfiguration 2

private theorem positive_reading {D : ℝ} (hD : 0 ≤ D) {F : Observable} {s : ℕ}
    (hb : IsBoundedObservable F) (hs : DependsOn F (box s : Set Site))
    (hF : ∀ σ, |F σ| ≤ D) :
    let G : Observable := fun σ => max (F σ) 0 / (D+1)
    IsBoundedObservable G ∧ DependsOn G (box s : Set Site) ∧
      ∀ σ, G σ ∈ Set.Icc (0 : ℝ) 1 := by
  have hpos : 0 < D+1 := by linarith
  have hu (σ : Ω) : max (F σ) 0 / (D+1) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (le_max_right _ _) hpos.le,
      (div_le_one hpos).mpr (max_le ((abs_le.mp (hF σ)).2.trans (by linarith)) hpos.le)⟩
  exact ⟨⟨(hb.1.max measurable_const).div_const _,1,
    fun σ => (abs_of_nonneg (hu σ).1).trans_le (hu σ).2⟩,
    fun _ _ he => congrArg (fun x : ℝ => max x 0 / (D+1)) (hs he),hu⟩

theorem signed {ν : ProbabilityMeasure Ω} {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    {t : ℕ → ℝ} (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (hu : (U : Filter ℕ) ≤ atTop)
    (ht : Tendsto t U atTop) (r h : ℕ → ℕ)
    (hp : ∀ G : ℕ → Observable,
      (∀ᶠ i in atTop, IsBoundedObservable (G i) ∧ DependsOn (G i) (box (128*r i+1) : Set Site) ∧
        (∀ σ, G i σ ∈ Set.Icc (0 : ℝ) 1)) →
      ∃ u : Ultra.sections (Light.Plane.family ν),
        (∀ᶠ i in atTop, ⇑(u.val i).val =ᵐ[ν.toMeasure] fun σ =>
          (ν.toMeasure[(Deletion.normalized ν (64*r i) * G i) ∘ reindex (turn (h i)) | face] σ : ℂ)) ∧
        ∃ y, Light.Plane.toWhole hν hW ht y = Ultra.vector U u)
    (v : Ultra.sections (Light.Plane.family ν)) (F : ℕ → Observable) {D : ℝ} (hD : 0 ≤ D)
    (hv : ∀ᶠ i in atTop, IsBoundedObservable (F i) ∧ DependsOn (F i) (box (128*r i+1) : Set Site) ∧
      (∀ σ, |F i σ| ≤ D) ∧
      (⇑(v.val i).val =ᵐ[ν.toMeasure] fun σ =>
        (ν.toMeasure[(Deletion.normalized ν (64*r i) * F i) ∘ reindex (turn (h i)) | face] σ : ℂ))) :
    ∃ y, Light.Plane.toWhole hν hW ht y = Ultra.vector U v := by
  let P (i : ℕ) : Observable := fun σ => max (F i σ) 0 / (D+1)
  let N (i : ℕ) : Observable := fun σ => max (-F i σ) 0 / (D+1)
  have hP : ∀ᶠ i in atTop, IsBoundedObservable (P i) ∧
      DependsOn (P i) (box (128*r i+1) : Set Site) ∧ (∀ σ, P i σ ∈ Set.Icc (0 : ℝ) 1) :=
    hv.mono fun i h => positive_reading hD h.1 h.2.1 h.2.2.1
  have hN : ∀ᶠ i in atTop, IsBoundedObservable (N i) ∧
      DependsOn (N i) (box (128*r i+1) : Set Site) ∧ (∀ σ, N i σ ∈ Set.Icc (0 : ℝ) 1) := by
    filter_upwards [hv] with i hi
    apply positive_reading (F := -F i) hD
    · simpa only [neg_one_smul] using hi.1.smul (-1)
    · exact fun _ _ he => congrArg Neg.neg (hi.2.1 he)
    · intro σ
      simpa only [Pi.neg_apply,abs_neg] using hi.2.2.1 σ
  obtain ⟨p,hp',yp,hyp⟩ := hp P hP
  obtain ⟨n,hn',yn,hyn⟩ := hp N hN
  let a : ℝ := D+1
  let c : ℂ := a
  refine ⟨c • (yp - yn),?_⟩
  rw [map_smul,map_sub,hyp,hyn,← map_sub,← map_smul]
  apply Ultra.vector_eq
  apply hu
  filter_upwards [hP,hN,hp',hn',hv] with i hPi hNi hpi hni hvi
  let b := Deletion.normalized ν (64*r i)
  let Z (G : Observable) : Observable := (b * G) ∘ reindex (turn (h i))
  have hb : IsBoundedObservable b :=
    .of_continuous ((Stress.Fixed.Gap.Report.holeWeight_continuous _).div_const _)
  have hPi' : Integrable (Z (P i)) ν.toMeasure :=
    ((hb.mul hPi.1).reindex _).integrable _
  have hNi' : Integrable (Z (N i)) ν.toMeasure :=
    ((hb.mul hNi.1).reindex _).integrable _
  have ha : a ≠ 0 := by dsimp [a]; linarith
  have he : Z (F i) = a • (Z (P i) - Z (N i)) := by
    funext σ
    let τ := reindex (turn (h i)) σ
    change b τ * F i τ = a * (b τ * (max (F i τ) 0 / a) - b τ * (max (-F i τ) 0 / a))
    rcases le_total 0 (F i τ) with hx | hx
    · rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),zero_div,mul_zero,sub_zero]
      field_simp
    · rw [max_eq_right hx,max_eq_left (neg_nonneg.mpr hx),zero_div,mul_zero,zero_sub]
      field_simp
  have hce : ν.toMeasure[Z (F i) | face] =ᵐ[ν.toMeasure]
      a • (ν.toMeasure[Z (P i) | face] - ν.toMeasure[Z (N i) | face]) := by
    rw [he]
    exact (condExp_smul a _ face).trans ((condExp_sub hPi' hNi' face).const_smul a)
  apply Subtype.ext
  apply Lp.ext
  change ⇑(c • ((p.val i).val - (n.val i).val)) =ᵐ[ν.toMeasure] ⇑(v.val i).val
  filter_upwards [Lp.coeFn_smul c ((p.val i).val - (n.val i).val),
    Lp.coeFn_sub (p.val i).val (n.val i).val,hpi,hni,hvi.2.2.2,hce] with σ hs hd hps hns hvs heσ
  change (p.val i).val σ = (ν.toMeasure[Z (P i) | face] σ : ℂ) at hps
  change (n.val i).val σ = (ν.toMeasure[Z (N i) | face] σ : ℂ) at hns
  change (v.val i).val σ = (ν.toMeasure[Z (F i) | face] σ : ℂ) at hvs
  change ν.toMeasure[Z (F i) | face] σ =
    a * (ν.toMeasure[Z (P i) | face] σ - ν.toMeasure[Z (N i) | face] σ) at heσ
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply] at hs hd
  rw [hs,hd,hps,hns,hvs,heσ,Complex.ofReal_mul,Complex.ofReal_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside
end
