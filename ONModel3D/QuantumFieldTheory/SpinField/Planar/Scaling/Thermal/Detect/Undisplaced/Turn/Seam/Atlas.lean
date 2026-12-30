module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Atlas
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Turn.Seam.Quarter

/-! Charts for the angle of a rotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation.Angular

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Rotation Stress.Fixed.Construction.Mesh.Rotation.Angular

variable {β : ℝ}

open Filter QFTInfra.Foundation
open NonGaussian (betaChi)
open Real (exp)
open Shear (Gap Regular Good rotate gamma)
open Harmonic (coord row seamCost)
open Seam (Branch targets samples)

variable {ν : Grid.Law} {V : Signal} {R N C : ℝ}
    {d : ℕ} {t j : Fin 3} {x : Config 2 (2*d)} {η : ℝ}

theorem LocalCharts.branch (hc : LocalCharts ν V R N C)
    (hν : Row β ν) (hd : 1 ≤ d) (hd' : (d:ℝ) ≤ N)
    (h : t ≠ j) (l : Fin (2*d) → Fin 2)
    (hr : cutoff R ≤ η) (hu : η ≤ 1) (hx : Shear.Gap t j η x)
    (θ : ℝ) (σ : Bool)
    (hreg : Shear.Regular (if σ then j else t) (if σ then t else j) (Shear.gamma N / 2) (Shear.rotate h θ x)) :
    ∃ F, Seam.Branch C N R (Seam.targets h x) (Seam.samples ν R (Angular.weight d η) l) θ F ∧
      ‖F θ - ((Angular.weight d η * pointMoment ν R l (Shear.rotate h θ x):ℝ):ℂ)‖ ≤ exp (-(2*N^9)) ∧
      ∀ b : ℝ, |b| ≤ 4*N^16 → F (Harmonic.coord θ b) =
        weighted V d (if σ then j else t) (if σ then t else j) l
          (Shear.rotate h θ x) (if σ then -b else b) η := by
  obtain ⟨F,hF,h₁⟩ := hc d hd hd' t j h l x η hr hu hx θ σ hreg
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  have hp := hd0.trans_le hd'
  have h₂ := h₁ θ (by rw [sub_self,abs_zero]; positivity)
  refine ⟨F,⟨hF,?_,?_⟩,h₂.2.1,fun b hb => (h₂.2.2 b hb).2⟩
  · exact fun s hs b hb => ((h₁ s hs).2.2 b hb).1
  · exact fun s k hs => Seam.Fits.quarter hν k (h₁ _ hs).1

theorem LocalCharts.choose (hc : LocalCharts ν V R N C)
    (hν : Row β ν) (hn : 2000 ≤ N)
    (hd : 1 ≤ d) (hd' : (d:ℝ) ≤ N) (h : t ≠ j) (l : Fin (2*d) → Fin 2)
    (hr : cutoff R ≤ η) (hu : η ≤ 1) (hx : Shear.Gap t j η x)
    (hg : Shear.Good t j (Shear.gamma N) x) (hp : 0 < η) (θ : ℝ) :
    ∃ F, Seam.Branch C N R (Seam.targets h x) (Seam.samples ν R (Angular.weight d η) l) θ F ∧
      ‖F θ - ((Angular.weight d η * pointMoment ν R l (Shear.rotate h θ x):ℝ):ℂ)‖ ≤ exp (-(2*N^9)) ∧
      ∀ b : ℝ, |b| ≤ N^16 →
        ∃ (u v : Fin 3) (s : ℝ), |s| = |b| ∧ Test N u v (Shear.rotate h θ x) η ∧
          F (Harmonic.coord θ b) = weighted V d u v l (Shear.rotate h θ x) s η := by
  have hn' : 0 < N := by linarith only [hn]
  have hγ : 0 < Shear.gamma N := by unfold Shear.gamma; positivity
  obtain ⟨σ,hσ⟩ := choose_axis hn h hg θ
  have htest := test_axis h hp hu hx θ σ hσ
  have hweak : Shear.Regular (if σ then j else t) (if σ then t else j)
      (Shear.gamma N / 2) (Shear.rotate h θ x) := by
    intro i k
    exact (mul_le_mul_of_nonneg_right (half_le_self hγ.le)
      (Shear.projection_nonneg ..)).trans (hσ i k)
  obtain ⟨F,hF,hreal,hread⟩ := (LocalCharts.branch hc) hν hd hd' h l hr hu hx θ σ hweak
  refine ⟨F,hF,hreal,?_⟩
  intro b hb
  refine ⟨_,_,if σ then -b else b, ?_, htest, hread b
    (by linarith only [hb,show 0 ≤ N^16 by positivity])⟩
  cases σ <;> simp

/-- The full periodic chart on a good table is recovered from the local
analytic comparison, without an assumption that the chosen axes match. -/
theorem atlas (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ N : ℝ in atTop, ∀ R : ℝ, exp (N^200) ≤ R →
      ∀ (β : ℝ) (ν : Grid.Law) (V : Signal), Row β ν →
        LocalCharts ν V R N C → Atlas ν V R N (C+1) := by
  filter_upwards [Seam.ready C hC] with N hN
  intro R hr β ν V hν hc d hd hd' t j h l x η hη hu hx hg
  have hs := hN R hr
  have hn : 0 < N := by linarith only [hs.large]
  have hr₀ : 0 < R := (Real.exp_pos _).trans_le hr
  have hp : 0 < η := lt_of_lt_of_le (by unfold cutoff; positivity) hη
  have hdim : (Fintype.card (Fin (2*d) × Fin 3) : ℝ) ≤ 6*N := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast
    linarith only [hd']
  have ha := (LocalCharts.choose hc) hν hs.large hd hd' h l hη hu hx hg hp
  obtain ⟨F,hcharts,hclose⟩ := Seam.Branch.patch hs hdim
    (X := Seam.targets h x) (Y := Seam.samples ν R (Angular.weight d η) l)
    (fun θ => by obtain ⟨G,hG,_⟩ := ha θ; exact ⟨G,hG⟩)
  refine ⟨F,⟨⟨hcharts,?_⟩,?_⟩,?_,?_⟩
  · intro b hb θ
    obtain ⟨G,hG,_⟩ := ha θ
    have hq := hG.bound θ (by rw [sub_self,abs_zero]; positivity) b
      (by linarith only [hb,show 0 ≤ N^16 by positivity])
    refine (norm_le_norm_sub_add _ (G (Harmonic.coord θ b))).trans ?_
    exact (add_le_add (hclose θ G hG b hb) hq).trans
      ((add_comm _ _).trans_le (bounded_sum hs.large hC))
  · intro b hb θ
    obtain ⟨G,hG,_,hread⟩ := ha θ
    obtain ⟨u,v,s,hb',ht,he⟩ := hread b hb
    refine ⟨u,v,l,Shear.rotate h θ x,s,η,hb',ht,?_⟩
    rw [← he]
    exact hclose θ G hG b (by linarith only [hb,show 0 ≤ N^16 by positivity])

  · intro θ
    obtain ⟨G,hG,hreal,_⟩ := ha θ
    have h₀ := hclose θ G hG 0 (by rw [abs_zero]; positivity)
    simp only [Harmonic.coord, Complex.ofReal_zero, zero_mul, add_zero] at h₀
    simp only [Harmonic.row, Harmonic.coord, Complex.ofReal_zero, zero_mul, add_zero]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (G θ) _).trans ?_
    rw [norm_sub_rev _ (G θ), norm_sub_rev (G θ) (F θ)]
    exact (add_le_add hreal h₀).trans (trace_sum hs.large)
  · intro hreg b hb
    have hh : Shear.Regular t j (Shear.gamma N / 2) (Shear.rotate h 0 x) := by
      rwa [Harmonic.rotate_zero]
    obtain ⟨G,hG,_,hread⟩ := (LocalCharts.branch hc) hν hd hd' h l hη hu hx 0 false hh
    have he := hread b (by linarith only [hb,show 0 ≤ N^16 by positivity])
    simp only [Bool.false_eq_true, ite_false, Harmonic.rotate_zero] at he
    rw [← he, norm_sub_rev]
    exact (hclose 0 G hG b (by linarith only [hb,show 0 ≤ N^16 by positivity])).trans
      (by unfold Harmonic.seamCost; linarith only [(Real.exp_pos (-(N^21))).le] : Harmonic.seamCost N ≤ 2*Harmonic.seamCost N)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation.Angular
end
