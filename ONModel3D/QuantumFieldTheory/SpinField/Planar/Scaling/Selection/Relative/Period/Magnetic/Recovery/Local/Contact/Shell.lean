module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Test

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Contact.Seam


/-! The concentric spherical cutoff is a disjoint sum of exact dilations. The innermost endpoint approaches zero inside the positive half-line. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Contact

open Filter MeasureTheory Set
open UniqueCFT.Rigidity.Profile (Vector)
open QFTInfra.Foundation (radius)
open Current.Multiple (norm_le_radius radius_le_norm)
open Insertion
open scoped Topology Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r s t ε : ℝ} {f g : Vector → E}


open scoped Pointwise
open QFTInfra.Foundation (Point)

variable {B d R : ℝ}

def edge (B R : ℝ) (k : ℕ) := (B^k)⁻¹ * R

def shell (B R : ℝ) (k : ℕ) := annulus (edge B R k) (edge B R (k+1))

theorem edge_pos (hb : 0 < B) (hr : 0 < R) (k : ℕ) : 0 < edge B R k :=
  mul_pos (inv_pos.mpr (pow_pos hb _)) hr

theorem monotone (hb : 1 < B) (hr : 0 < R) : Antitone (edge B R) := by
  intro j k hj
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos (zero_lt_one.trans hb) j)
    (pow_le_pow_right₀ hb.le hj)) hr.le

theorem cutoff (hb : 1 < B) (hr : 0 < R) (hd : 0 < d) :
    Tendsto (fun k => edge B R k / d) atTop (𝓝[>] 0) := by
  have h := ((tendsto_pow_atTop_atTop_of_one_lt hb).inv_tendsto_atTop.mul_const R).div_const d
  rw [zero_mul,zero_div] at h
  exact tendsto_nhdsWithin_iff.mpr ⟨h,.of_forall fun _ =>
    div_pos (edge_pos (zero_lt_one.trans hb) hr _) hd⟩

theorem scale_shell (hb : 0 < B) (R : ℝ) (k : ℕ) :
    (B^k)⁻¹ • shell B R 0 = shell B R k := by
  have ht := inv_pos.mpr (pow_pos hb k)
  have hh (x : Vector) : (B^k)⁻¹ • x ∈ shell B R k ↔ x ∈ shell B R 0 := by
    have he : edge B R (k+1) = (B^k)⁻¹ * edge B R (0+1) := by
      simp only [edge,Nat.zero_add,pow_succ,mul_inv,mul_assoc,pow_zero,one_mul]
    have hz : edge B R 0 = R := by rw [edge,pow_zero,inv_one,one_mul]
    simp only [shell,annulus,mem_ofPred_eq,Stress.Geometry.radius_smul ht.le,he,hz,
      mul_lt_mul_iff_right₀ ht]
    exact and_congr_right fun _ => mul_le_mul_iff_right₀ ht
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (hh y).mpr hy
  intro hx
  exact ⟨B^k • x,(hh _).mp (by rwa [inv_smul_smul₀ (pow_ne_zero _ hb.ne')]),
    inv_smul_smul₀ (pow_ne_zero _ hb.ne') _⟩

theorem scale_integral (hb : 0 < B) (R : ℝ) (k : ℕ) (f : Vector → ℝ) :
    (∫ z in shell B R 0, ((B^k)⁻¹)^3 * f ((B^k)⁻¹ • z)) =
      ∫ z in shell B R k, f z := by
  have hd : Module.finrank ℝ Vector = 3 := by change Module.finrank ℝ (Point 2) = 3; simp [Point]
  have ht := inv_pos.mpr (pow_pos hb k)
  rw [integral_const_mul,Measure.setIntegral_comp_smul_of_pos volume f _ ht,hd,smul_eq_mul,
    scale_shell hb,mul_inv_cancel_left₀ (pow_ne_zero _ ht.ne')]

theorem accumulated (hb : 1 < B) (hr : 0 < R)
    (hf : ∀ k, IntegrableOn f (shell B R k)) (k : ℕ) :
    IntegrableOn f (annulus R (edge B R k)) ∧
      (∑ j ∈ Finset.range k, ∫ z in shell B R j, f z) =
        ∫ z in annulus R (edge B R k), f z := by
  induction k with
  | zero =>
    have he : annulus R (edge B R 0) = ∅ := by
      ext x
      simp only [annulus,edge,pow_zero,inv_one,one_mul,mem_ofPred_eq,mem_empty_iff_false,
        iff_false]
      exact fun h => h.1.not_ge h.2
    simp [he]
  | succ k ih =>
    have hu : annulus R (edge B R (k+1)) = annulus R (edge B R k) ∪ shell B R k := by
      have h₁ := monotone hb hr (Nat.le_succ k)
      have h₂ : edge B R k ≤ R := by
        simpa only [show edge B R 0 = R by simp [edge]] using monotone hb hr (Nat.zero_le k)
      ext z
      simp only [annulus,shell,mem_ofPred_eq,mem_union]
      constructor
      · rintro ⟨a,b⟩
        rcases lt_or_ge (edge B R k) (radius z) with c|c
        · exact Or.inl ⟨c,b⟩
        exact Or.inr ⟨a,c⟩
      rintro (⟨a,b⟩|⟨a,b⟩)
      · exact ⟨h₁.trans_lt a,b⟩
      exact ⟨a,b.trans h₂⟩
    have hd : Disjoint (annulus R (edge B R k)) (shell B R k) :=
      disjoint_left.mpr fun _ hz hx => hz.1.not_ge hx.2
    rw [hu,Finset.sum_range_succ,ih.2]
    exact ⟨ih.1.union (hf k),(setIntegral_union hd (measurable_annulus _ _) ih.1 (hf k)).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Contact
end
