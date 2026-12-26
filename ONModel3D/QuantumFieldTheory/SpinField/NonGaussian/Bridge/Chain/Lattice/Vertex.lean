module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Profile.Scope

/-! Two ordinary legs that end at one double site. When the double site is separated from both legs the reading is at most a constant times its natural unit, even when the legs approach each other. The exchange with an auxiliary distant leg separates them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open StatisticalMechanics.PhaseDiagram.XY
open Harmonic (Label value)
open Harmonic.Limit (Joint)
open Harmonic.Scale (Gap)
open Dipole (corr corr_dipole)
open Qualification (amplitude amplitude_pos)
open Critical (mem_box_norm)
open scoped Topology
variable {ι : Type} {f : Filter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {Λ : Finset Site} {η t : ℝ} {n : ℕ} {F : Critical.Spacing → SpinConfiguration 2 → Field 2}

def vertexLabel : Fin 3 → Label := ![.plus,.plus,.doubleMinus]

/-- Two positive legs at a and b against a negative double at x. -/
def vertex (ν : ProbabilityMeasure (SpinConfiguration 2)) (a b x : Site) : ℝ :=
  corr ν (evaluation a * evaluation b / evaluation x^2)

theorem vertex_value (a b x : Site) : value ν vertexLabel ![a,b,x] = vertex ν a b x := by
  rw [value,Harmonic.product,Fin.prod_univ_three,vertex,div_eq_mul_inv]
  rfl

theorem vertex_comm (a b x : Site) : vertex ν a b x = vertex ν b a x := by
  rw [vertex,vertex,mul_comm (evaluation a)]

theorem vertex_nonneg (hν : IsFreeBoundaryState betaChi ν) (a b x : Site) : 0 ≤ vertex ν a b x :=
  Dipole.corr_nonneg hν _

theorem vertex_norm (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) :
    Harmonic.norm ν R vertexLabel = axial ν R * amplitude ν R := by
  rw [Harmonic.norm,Harmonic.scale,Fin.prod_univ_three]
  change Real.sqrt _*Real.sqrt _*_ = _
  rw [Real.mul_self_sqrt (Threshold.axial_pos hν R).le]
  rfl

theorem vertex_triangle (hν : IsFreeBoundaryState betaChi ν) (a b u x : Site) :
    vertex ν a b x * twoPoint ν (u-x) ≤
      vertex ν a u x * twoPoint ν (b-x) + vertex ν b u x * twoPoint ν (a-x) := by
  have h := Harmonic.Row.upper hν (evaluation u / evaluation x) a u b x
  simp only [Harmonic.Row.leg] at h
  have h₂ (c : Site) : evaluation u / evaluation x * evaluation c / evaluation u =
      evaluation c / evaluation x := by
    rw [div_mul_eq_mul_div,div_right_comm,mul_div_cancel_left]
  have h₃ (c d : Site) : evaluation c / evaluation x * evaluation d / evaluation x =
      evaluation d * evaluation c / evaluation x^2 := by
    rw [div_mul_eq_mul_div,div_div,sq,mul_comm (evaluation c)]
  rw [h₂,h₂,h₃,h₃,h₃,mul_comm (evaluation b) (evaluation a),corr_dipole hν,corr_dipole hν,corr_dipole hν] at h
  rw [vertex,vertex,vertex]
  linarith only [h]

theorem vertex_box (hν : IsFreeBoundaryState betaChi ν) (a b x : ↥Λ) :
    pairResponse (freeGraph betaChi_pos.le Λ) 1 a b x ≤ vertex ν a.val b.val x.val := by
  rw [← Sector.residual_pair _ (by exact zero_le_one)]
  have h := word_le hν vertexLabel ![a,b,x]
  have hp : pos vertexLabel ![a,b,x] = Pi.single b 1 + Pi.single a 1 := by
    rw [pos,Fin.sum_univ_three]
    change (1:ℕ)•Pi.single a 1+(1:ℕ)•Pi.single b 1+(0:ℕ)•Pi.single x 1 = _
    rw [one_smul,one_smul,zero_smul,add_zero,add_comm]
  have hn : neg vertexLabel ![a,b,x] = Pi.single x 1 + Pi.single x 1 := by
    rw [neg,Fin.sum_univ_three]
    change (0:ℕ)•Pi.single a 1+(0:ℕ)•Pi.single b 1+(2:ℕ)•Pi.single x 1 = _
    rw [zero_smul,zero_smul,zero_add,zero_add,two_nsmul]
  rw [hp,hn] at h
  refine h.trans_eq ?_
  rw [← vertex_value]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem gap_three {a b x : Site} {r : ℝ} (hab : r ≤ dist a b) (ha : r ≤ dist a x) (hb : r ≤ dist b x) :
    Gap ![a,b,x] r := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact hab
    | exact ha
    | exact hb
    | exact hab.trans_eq (dist_comm _ _)
    | exact ha.trans_eq (dist_comm _ _)
    | exact hb.trans_eq (dist_comm _ _)

theorem gap_two {a b : Site} {r : ℝ} (hab : r ≤ dist a b) : Gap ![a,b] r := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact hab
    | exact hab.trans_eq (dist_comm _ _)

/-- A site away from a given box. -/
theorem distant (L n : ℕ) : ∃ u ∈ box ((L+1)*2^n), ∀ z ∈ box (L*2^n), (2:ℝ)^n ≤ dist u z := by
  refine ⟨Pi.single 0 (((L+1)*2^n:ℕ):ℤ),mem_box_norm.mpr ?_,fun z hz => ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr fun i => ?_
    rcases eq_or_ne i 0 with rfl | hi
    · rw [Pi.single_eq_same,Int.norm_natCast]
    · rw [Pi.single_eq_of_ne hi,norm_zero]
      exact Nat.cast_nonneg _
  · refine le_trans ?_ (dist_le_pi_dist _ _ 0)
    have h := (norm_le_pi_norm z 0).trans (mem_box_norm.mp hz)
    rw [Pi.single_eq_same,Int.dist_eq]
    rw [Int.norm_eq_abs] at h
    have h' := le_abs_self ((z 0:ℤ):ℝ)
    refine le_trans ?_ (le_abs_self _)
    push_cast at h ⊢
    linarith only [h,h']

theorem vertex_bound_on {P : ℕ → Prop} (h : Joint ν η f v) (hw : Long.Profile.Scope ν η P)
    (hv : ∀ᶠ i in f, P (v i)) (_hη : 0 < η) (hη' : η < 1/8)
    (ht : 0 < t) (L : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in f, ∀ a ∈ box (L*2^(v i)), ∀ b ∈ box (L*2^(v i)), ∀ x ∈ box (L*2^(v i)),
      t*(2:ℝ)^(v i) ≤ dist a x → t*(2:ℝ)^(v i) ≤ dist b x →
        vertex ν a b x ≤ K*(axial ν (2^(v i))*amplitude ν (2^(v i))) := by
  have hν := h.free
  obtain ⟨C,hC,hc⟩ := hw.control hν hη'
  have ht' : 0 < min t 1 := lt_min ht one_pos
  obtain ⟨K₂,hK₂,h₂⟩ := separated_le_on hν hc hC ht' (min_le_right _ _) (Fin 2)
  obtain ⟨K₃,hK₃,h₃⟩ := separated_le_on hν hc hC ht' (min_le_right _ _) (Fin 3)
  obtain ⟨c,hc0,hlow⟩ := Harmonic.Pair.fixed_lower h .magnetic (2*L+1)
  refine ⟨2*K₂*K₃/c,by positivity,?_⟩
  filter_upwards [h.grows.eventually h₂,h.grows.eventually h₃,hlow,hv] with i e₂ e₃ el hs a ha b hb x hx hax hbx
  have hp : (0:ℝ) < 2^(v i) := by positivity
  have hm : min t 1*(2:ℝ)^(v i) ≤ t*2^(v i) := mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le
  have hm' : min t 1*(2:ℝ)^(v i) ≤ 2^(v i) := mul_le_of_le_one_left hp.le (min_le_right _ _)
  obtain ⟨u,hu,hd⟩ := distant L (v i)
  have hA := Threshold.axial_pos hν (2^(v i))
  have hB := amplitude_pos hν (2^(v i))
  have two {y : Site} (hy : t*(2:ℝ)^(v i) ≤ dist y x) : twoPoint ν (y-x) ≤ K₂*axial ν (2^(v i)) := by
    have hq := e₂ hs ![y,x] (gap_two (hm.trans hy)) (Harmonic.Pair.labels .magnetic)
    rw [Harmonic.Pair.norm_eq hν] at hq
    refine le_of_eq_of_le ?_ hq
    rw [value,Harmonic.product,Fin.prod_univ_two]
    change _ = corr ν (evaluation y * (evaluation x)⁻¹)
    rw [← div_eq_mul_inv,corr_dipole hν]
  have three {y : Site} (hy : t*(2:ℝ)^(v i) ≤ dist y x) (hy' : y ∈ box (L*2^(v i))) :
      vertex ν y u x ≤ K₃*(axial ν (2^(v i))*amplitude ν (2^(v i))) := by
    have hq := e₃ hs ![y,u,x] (gap_three (hm'.trans ((hd y hy').trans_eq (dist_comm _ _))) (hm.trans hy)
      (hm'.trans (hd x hx))) vertexLabel
    rwa [vertex_value,vertex_norm hν] at hq
  have hl : c*axial ν (2^(v i)) ≤ twoPoint ν (u-x) := el (u-x) (mem_box_norm.mpr (by
    refine (norm_sub_le _ _).trans ((add_le_add (mem_box_norm.mp hu) (mem_box_norm.mp hx)).trans_eq ?_)
    push_cast
    ring))
  have hT := vertex_triangle hν a b u x
  have h₀ := vertex_nonneg hν a b x
  have hz := (mul_le_mul_of_nonneg_left hl h₀).trans (hT.trans (add_le_add
    (mul_le_mul (three hax ha) (two hbx) (Harmonic.Pair.positive hν .magnetic _).le (by positivity))
    (mul_le_mul (three hbx hb) (two hax) (Harmonic.Pair.positive hν .magnetic _).le (by positivity))))
  rw [div_mul_eq_mul_div,le_div_iff₀ hc0]
  refine le_of_mul_le_mul_right ?_ hA
  linarith only [hz]

theorem vertex_bound (h : Joint ν η f v) (hF : IsNormalized ν F) (hW : VanishingFourth ν F)
    (hη : 0 < η) (hη' : η < 1/8) (ht : 0 < t) (L : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in f, ∀ a ∈ box (L*2^(v i)), ∀ b ∈ box (L*2^(v i)), ∀ x ∈ box (L*2^(v i)),
      t*(2:ℝ)^(v i) ≤ dist a x → t*(2:ℝ)^(v i) ≤ dist b x →
        vertex ν a b x ≤ K*(axial ν (2^(v i))*amplitude ν (2^(v i))) :=
  vertex_bound_on h (Long.Profile.Scope.of_vanishing h.free hF hW hη hη') h.selected
    hη hη' ht L

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
end
