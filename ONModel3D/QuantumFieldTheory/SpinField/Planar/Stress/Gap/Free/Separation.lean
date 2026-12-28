module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Separation.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Separation.Power

/-! # Magnetic word bounds in the original coordinates -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Reading

open Filter MeasureTheory
open Critical NonGaussian Scaling QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_vanishing)
open Tier (Space basis)
open scoped Topology InnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {m : ℕ} {ι E : Type} {ρ : E → ι} {σ : Fin 2 → ι}
    {Y : ι → PointSource n} {H : PointSource.Collection ι} {l : Fin m → Fin 2}
    {x y : E} {a : Fin m → Space} {Δ : ℝ}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

open Motion

/-- In a macroscopic annulus only the radii of the magnetic legs
follow the small separation scale. -/
theorem packed (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hH : PointSource.Joint ν Y H)
    (hσ : ∀ c, (Y (σ c)).X = (PointSource.spin z n c).X)
    (hx : (Y (ρ x)).Degree 3) (hy : (Y (ρ y)).Degree 3) (l : Fin m → Fin 2) :
    Motion.Packed (basis 2) Δ (correl H ρ σ l x y) := by
  obtain ⟨R,A,hR,hA,hb⟩ := separation hν hS h ht hn hH hσ hx hy l
  intro c hc
  obtain ⟨d,hd,hd'⟩ := exists_between (show 0 < min R (min (1/200) (c/40)) by positivity)
  have h₁ := hd'.trans_le (min_le_left ..)
  have h₂ : d < 1/200 := hd'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h₃ : d < c/40 := hd'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨A * d ^ (-(3:ℝ)) * d ^ (-(3:ℝ)) * (d ^ (-Δ))^m,?_⟩
  intro s hs hs' y hy hz
  have he := mul_le_of_le_one_right hd.le hs'
  have hgap : 20*(d*s+d*s) < c*s := by
    have h' : 40*d < c := by linarith only [h₃]
    linarith only [mul_lt_mul_of_pos_right h' hs]
  refine (hb d d (fun _ => d*s) y hd h₁ hd h₁ (fun _ => ⟨mul_pos hd hs, he.trans_lt h₁⟩)
    (by linarith only [h₂]) (fun i => by linarith only [h₂,he,(hy i).1])
    (fun i => by linarith only [h₂,he,(hy i).2.2]) (fun i j hij => hgap.trans_le (hz i j hij))).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Real.mul_rpow hd.le hs.le,mul_pow,← mul_assoc _ ((d ^ (-Δ))^m)]

private theorem single_power (i : Fin m) {d t : ℝ} (hd : 0 < d) (ht : 0 < t) (q : ℝ) :
    (∏ j, (if j = i then d*t else d)^q) = (d^q)^m * t^q := by
  have he (j) : (if j = i then d*t else d)^q = d^q * (if j = i then t^q else 1) := by
    split
    · exact Real.mul_rpow hd.le ht.le
    · exact (mul_one _).symm
  simp only [he,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Fintype.prod_ite_eq']

/-- Near the first insertion only that insertion and the approaching
magnetic point pay an inverse power of their distance. -/
theorem near (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hH : PointSource.Joint ν Y H)
    (hσ : ∀ c, (Y (σ c)).X = (PointSource.spin z n c).X)
    (hx : (Y (ρ x)).Degree 3) (hy : (Y (ρ y)).Degree 3) (l : Fin m → Fin 2)
    (ha : Motion.Admissible (basis 2) a) (hg : Motion.Generic (basis 2) a) :
    ∀ i, ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in 𝓝[≠] (-a i),
      |correl H ρ σ l x y (original (basis 2) a t)| ≤
        B * ‖fromChart (basis 2) (a i+t)‖ ^ (-(3+Δ)) := by
  obtain ⟨R,A,hR,hA,hb⟩ := separation hν hS h ht hn hH hσ hx hy l
  intro i
  obtain ⟨d,hd,hr,hd',hsep⟩ := room (Tier.basis_unit 2) ha hg i hR
  refine ⟨A * d^(-(3:ℝ)) * d^(-(3:ℝ)) * (d^(-Δ))^m,by positivity,?_⟩
  filter_upwards [hsep] with t ht
  obtain ⟨h₁,h₂,hu,hv,hw⟩ := ht
  let b := original (basis 2) a t
  let w := ‖b i‖
  have hw₀ : 0 < w := h₁
  have hw₁ : d*w ≤ d := mul_le_of_le_one_right hd.le h₂.le
  let r : Fin m → ℝ := fun j => if j = i then d*w else d
  have hr₁ (j) : r j ≤ d := by unfold r; split <;> first | exact hw₁ | exact le_rfl
  have hr₂ (j) : 0 < r j ∧ r j < R := by
    refine ⟨?_,(hr₁ j).trans_lt hr⟩
    unfold r
    split <;> positivity
  have h₀ (j : Fin m) : 20*(d*w + r j) < ‖b j‖ := by
    by_cases he : j = i
    · subst j
      rw [show r i = d*w from ite_eq_left rfl]
      change 20*(d*w + d*w) < w
      linarith only [mul_lt_mul_of_pos_right hd' hw₀]
    · have hj : 40*d < ‖b j‖ := hu j he
      linarith only [hr₁ j,hw₁,hj]
  have hsub (j : Fin m) : 20*(d + r j) < dist (b j) (basis 2) :=
    lt_of_le_of_lt (by linarith only [hr₁ j]) (show 40*d < dist (b j) (basis 2) from hv j)
  have hgap (j k : Fin m) (he : j ≠ k) : 20*(r j + r k) < dist (b j) (b k) :=
    lt_of_le_of_lt (by linarith only [hr₁ j,hr₁ k])
      (show 40*d < dist (b j) (b k) from hw j k he)
  refine (hb (d*w) d r b (by positivity) (hw₁.trans_lt hr) hd hr hr₂
    (by linarith only [hw₁,hd']) h₀ hsub hgap).trans_eq ?_
  change _ = _ * w ^ (-(3+Δ))
  rw [show (∏ j, r j^(-Δ)) = (d^(-Δ))^m * w^(-Δ) from single_power i hd hw₀ (-Δ),
    Real.mul_rpow hd.le hw₀.le,neg_add,Real.rpow_add hw₀]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Reading
end
