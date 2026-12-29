module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Zoom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Erase
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Branching of tables. The common price of all conformal images is
multiplicative for separate balls, bounds the correlation, and is finite
for one field with the expected power of the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric MvPolynomial
open Critical.Interaction (UnitTwoPoint)
open Stress (magneticExtension)
open Stress.Geometry (radius_neg)
open Current.Multiple (norm_le_radius)
open Collision.Ring (radius_le_two_norm)
open Equator.Rigid (normalizedKernel Measured)

namespace Table

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem act_place {Δ : ℝ} {T : Table} {U : Set (Point 2)} (h : Motion) (v : Point 2)
    (hT : T ∈ Clean U) : act Δ h T = place (-v) (act Δ (h.carry 1 (by simp) v) T) := by
  rw [act,act,place,push_push]
  refine push_congr hT (fun x _ => ?_) fun x _ => (mul_one _).symm
  change h.map x = (h.carry 1 _ v).map x + -v
  rw [Motion.carry_map,Matrix.one_mulVec,add_neg_cancel_right]

/-- Tables in separate balls. The common price of the product is bounded
by the product of the common prices, with one factor for each ball. -/
theorem branch (hν : IsFreeBoundaryState betaChi ν) : ∃ C : ℝ, 0 < C ∧
    ∀ {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {Δ : ℝ}, Q ∈ clusterLaws ν F p →
      ∀ {n : ℕ} (v : Fin n → Point 2) (ρ M : Fin n → ℝ) (T : Fin n → Table)
        {c : Point 2} {r : ℝ}, 0 < r → (∀ i, 0 < ρ i) → (∀ i, T i ∈ Clean (Ball (v i) (ρ i))) →
        (∀ i j, i ≠ j → 200*(ρ i + ρ j) < radius (v i - v j)) →
        (∀ i, radius (v i - c) ≤ r/4) → (∀ i, 64*ρ i ≤ r) →
        (∀ i, Moved hν F p Q Δ (T i) (v i) (ρ i) (M i)) →
        Moved hν F p Q Δ (∏ i, T i) c r (C^n * ∏ i, M i) := by
  obtain ⟨C,hC,hc⟩ := product hν
  refine ⟨C,hC,?_⟩
  intro F p Q Δ hQ n v ρ M T c r hr hρ hT hv hvc hρr hM h h₀ hf
  have hf' : Far h c r 64 := hf.relax hr le_rfl (by linarith only [hr])
  have hhalf : Far h c (r/2) 64 := hf.relax (half_pos hr) le_rfl (by linarith only [hr])
  have hin (i) : v i ∈ Ball c (r/2) := by
    change radius (v i - c) < r/2
    linarith only [hvc i,hr]
  have hin' (i) : v i ∈ Ball c r := by
    change radius (v i - c) < r
    linarith only [hvc i,hr]
  have hw : 0 < h.weight c := Motion.weight_pos hf.center
  let g (i : Fin n) : Motion := h.carry 1 (by simp) (-h.map (v i))
  have hg₀ (i) : (g i).map (v i) = 0 := by
    change (h.carry 1 _ _).map (v i) = 0
    rw [Motion.carry_map,Matrix.one_mulVec,add_neg_cancel]
  have hgw (i) : (g i).weight (v i) = h.weight (v i) := rfl
  have hgf (i) : Far (g i) (v i) (ρ i) 1024 := by
    refine ⟨hρ i,by norm_num,?_⟩
    have h₁ := radius_sub_le h.pole (v i) c
    have h₂ := hf.far
    change _ ≤ radius (h.pole - v i)
    linarith only [h₁,h₂,hvc i,hρr i,hr]
  have hwi (i) : 0 < h.weight (v i) := Motion.weight_pos (hf'.apart (hin' i))
  have hwu (i) := hf'.weight_upper (hin' i)
  let R (i : Fin n) : ℝ := 2*(h.weight (v i) * ρ i)
  have hR (i) : 0 < R i := mul_pos two_pos (mul_pos (hwi i) (hρ i))
  have hRu (i) : R i ≤ 4*(h.weight c * ρ i) := by
    have := mul_le_mul_of_nonneg_right (hwu i) (hρ i).le
    change 2*(h.weight (v i) * ρ i) ≤ _
    linarith only [this]
  have he : act Δ h (∏ i, T i) = ∏ i, place (h.map (v i)) (act Δ (g i) (T i)) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [act_place h (-h.map (v i)) (hT i),neg_neg]
  rw [he]
  refine hc hQ (fun i => h.map (v i)) R M _ (by positivity) hR (fun i => ?_) (fun i j hij => ?_)
    (fun i => ?_) (fun i => hM i (g i) (hg₀ i) (hgf i))
  · exact act_inside (g i) (hT i) ((hgf i).relax (hρ i) le_rfl (by linarith only [hρ i])) (hg₀ i)
  · have h₁ := hf'.separate (hin' i) (hin' j)
    have h₂ := mul_lt_mul_of_pos_left (hv i j hij) hw
    have h₃ := radius_le_two_norm (h.map (v i) - h.map (v j))
    change radius (h.map (v i) - h.map (v j)) ≤ _ at h₃
    rw [dist_eq_norm]
    linarith only [h₁,h₂,h₃,hRu i,hRu j,mul_pos hw (hρ i),mul_pos hw (hρ j)]
  · have h₁ := hhalf.image (hin i)
    rw [h₀,sub_zero] at h₁
    have h₂ := norm_le_radius (h.map (v i))
    have h₃ := mul_le_mul_of_nonneg_left (hρr i) hw.le
    linarith only [h₁,h₂,h₃,hRu i,mul_pos hw hr]

/-- The correlation of a table is bounded by its common price. -/
theorem value_bound (hν : IsFreeBoundaryState betaChi ν) : ∃ C : ℝ, 0 < C ∧
    ∀ {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {Δ : ℝ}, IsRawField F → p ≠ 0 →
      Q ∈ clusterLaws ν F p →
      (magneticExtension (normalizedKernel Q)).IsConformal (fun _ => Δ) →
      ∀ {T : Table} {c : Point 2} {r M : ℝ}, 0 < r → T ∈ Clean (Ball c r) →
        Moved hν F p Q Δ T c r M → |value (normalizedKernel Q) T| ≤ C*M := by
  obtain ⟨C,hC,hc⟩ := controlled hν
  refine ⟨C,hC,?_⟩
  intro F p Q Δ hS hp hQ hK T c r M hr hT hM
  have hρ : 0 < 1024*r := by positivity
  have hσ : (1:ℝ)^2 = 1 := one_pow 2
  let h := face c (1024*r) 1 hρ
  have hf : Far h c r 1024 := ⟨hr,by norm_num,by rw [face_pole hρ hσ]⟩
  have hf' : Far h c r 64 := hf.relax hr le_rfl (by linarith only [hr])
  have hin := act_inside (Δ := Δ) h hT hf' (face_center hρ hσ)
  have hP := hM h (face_center hρ hσ) hf
  rw [← value_act hK h hT hf'.pole_off]
  exact (hc hS hp hQ (mul_pos two_pos (mul_pos (Motion.weight_pos hf.center) hr)) hin hP).1

/-- One field has a common price in every ball which contains it well
inside. The dependence on the radius is the dimension of the field. -/
theorem leg_moved (hν : IsFreeBoundaryState betaChi ν) {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ : ℝ} (hS : IsRawField F) (hp : p ≠ 0) (hw : Measured ν F p)
    (hQ : Q ∈ clusterLaws ν F p) (hU : UnitTwoPoint (normalizedKernel Q) Δ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (l : Fin 2) (x c : Point 2) (r : ℝ), 0 < r → radius (x - c) ≤ r/4 →
      Moved hν F p Q Δ (r^Δ • X (l,x)) c r A := by
  obtain ⟨C,hC,hc⟩ := branch hν
  have hclean (l : Fin 2) : (X (l,(0 : Point 2)) : Table) ∈ Clean (Ball 0 (1/64)) := by
    have he : (X (l,(0 : Point 2)) : Table) = word {(l,0)} := by rw [word,Finset.prod_singleton]
    rw [he]
    refine clean_word (fun v hv => ?_) (by simp)
    rw [Finset.mem_singleton.mp hv]
    change radius ((0 : Point 2) - 0) < 1/64
    rw [sub_self]
    simp [radius]
  choose A hA using fun l => moved_exists (hν := hν) hS hp hw hQ hU (hclean l)
  have hA' (l) : 0 ≤ A l := (hA l).nonneg (by norm_num) hQ
  refine ⟨C * ∑ l, A l,by have := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => hA' l; positivity,?_⟩
  intro l x c r hr hx
  have h₁ := (hA l).zoom (v := x) hr (hclean l)
  have he : zoom Δ x r (X (l,(0 : Point 2))) = r^Δ • X (l,x) := by
    rw [zoom,push_X,smul_eq_C_mul,smul_zero,add_zero]
  rw [he,smul_zero,add_zero] at h₁
  have hcl : (r^Δ • X (l,x) : Table) ∈ Clean (Ball x (r*(1/64))) := by
    refine Submodule.smul_mem _ _ ?_
    have he : (X (l,x) : Table) = word {(l,x)} := by rw [word,Finset.prod_singleton]
    rw [he]
    refine clean_word (fun v hv => ?_) (by simp)
    rw [Finset.mem_singleton.mp hv]
    change radius (x - x) < r*(1/64)
    rw [sub_self]
    have hz : radius (0 : Point 2) = 0 := by simp [radius]
    rw [hz]
    positivity
  have h₂ := hc hQ (fun _ : Fin 1 => x) (fun _ => r*(1/64)) (fun _ => A l)
    (fun _ => r^Δ • X (l,x)) hr (fun _ => by positivity) (fun _ => hcl)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim) (fun _ => hx)
    (fun _ => by linarith only [hr]) (fun _ => h₁)
  rw [Finset.univ_unique,Finset.prod_singleton,Finset.prod_singleton,pow_one] at h₂
  refine h₂.mono (mul_le_mul_of_nonneg_left ?_ hC.le)
  exact Finset.single_le_sum (fun l _ => hA' l) (Finset.mem_univ l)

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end
