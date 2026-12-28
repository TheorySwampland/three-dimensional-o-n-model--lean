module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.PointVector

/-! The one-leg and three-leg Gram entries of the same magnetic
moment family. Both are measured in the physical unit of the kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb

open Critical Critical.Interaction QFTInfra.Foundation
open Critical.Rotation (ChartDensity JointMirrors Positive mirrorPair point chart)
open scoped InnerProductSpace

def pair (K : Kernel 2) (x y : Point 2) := K 2 ![0,0] ![x,y]

def four (K : Kernel 2) (x : Config 2 4) := K 4 (fun _ => 0) x

def Chart (K : Kernel 2) : Prop :=
  ∃ (M : MomentFamily 2) (T : Rotation.Kernel 2) (c : ℝ), 0 < c ∧
    JointMirrors M ∧ ChartDensity M T ∧
    ∀ n (l : Fin n → Fin 2) (X : Config 2 n), X ∈ chart n → K n l X = c ^ n * T n l X

variable {K : Kernel 2}

theorem Chart.vectors (h : Chart K) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (v : (k : ℕ) → Config 2 k → H), ∀ (k l : ℕ) (x : Config 2 k) (y : Config 2 l),
        Positive 0 x → Positive 0 y →
          ⟪v k x,v l y⟫_ℂ = (K (k+l) (fun _ => 0) (mirrorPair 0 x y) : ℂ) := by
  obtain ⟨M,T,c,_,hr,hd,hK⟩ := h
  let v (k : ℕ) (x : Config 2 k) :=
    ((c:ℂ)^k) • point (hr.axis 0) (fun _ => 0) x
  refine ⟨(hr.axis 0).gram.Space,inferInstance,inferInstance,v,?_⟩
  intro k l x y hx hy
  let a (n : ℕ) : Fin n → Fin 2 := fun _ => 0
  have he : Fin.append (a k) (a l) = a (k+l) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [a]
  unfold v
  rw [inner_smul_left,inner_smul_right,map_pow,Complex.conj_ofReal]
  erw [hd.point_gram (hr.axis 0) (a k) (a l) hx hy,he,hK _ _ _ (hx.pair hy)]
  rw [Complex.ofReal_mul,Complex.ofReal_pow,pow_add,mul_assoc]
  rfl

private theorem weighted_cauchy {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (v : Fin n → H) (u : H) (w : Fin n → ℝ)
    (A : Fin n → ℝ) (B : Fin n → Fin n → ℝ)
    (ha : ∀ i, ⟪v i,u⟫_ℂ = A i) (hb : ∀ i j, ⟪v i,v j⟫_ℂ = B i j) :
    (∑ i, w i * A i) ^ 2 ≤ (∑ i, ∑ j, w i * w j * B i j) * ‖u‖^2 := by
  let x := ∑ i, (w i : ℂ) • v i
  have he : ⟪x,u⟫_ℂ = ((∑ i, w i * A i : ℝ) : ℂ) := by
    simp only [x,sum_inner,inner_smul_left,Complex.conj_ofReal,ha,
      Complex.ofReal_sum,Complex.ofReal_mul]
  have hd : ⟪x,x⟫_ℂ = ((∑ i, ∑ j, w i * w j * B i j : ℝ) : ℂ) := by
    simp only [x,sum_inner,inner_sum,inner_smul_left,inner_smul_right,Complex.conj_ofReal,hb,
      Complex.ofReal_sum,Complex.ofReal_mul,mul_assoc,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hx : ‖x‖ ^ 2 = ∑ i, ∑ j, w i * w j * B i j := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow]
    rwa [inner_self_eq_norm_sq_to_K] at hd
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) x u) 2
  rwa [he,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,hx] at h

open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)

def mirror : Point 2 ≃L[ℝ] Point 2 := (coordinateFieldMirror 0).reflect

theorem mirror_time (x : Point 2) : mirror x 0 = -x 0 := by
  simp [mirror,coordinateFieldMirror]

theorem mirror_twice (x : Point 2) : mirror (mirror x) = x := by
  funext i
  by_cases hi : i = 0 <;> simp [mirror,coordinateFieldMirror,hi]

private def single (x : Point 2) : Config 2 1 := fun _ => mirror x

private theorem one_three (x : Point 2) (y : Config 2 3) :
    mirrorPair 0 (single x) y = ![x,y 0,y 1,y 2] := by
  funext i
  fin_cases i
  · exact mirror_twice x
  · rfl
  · rfl
  · rfl

private theorem one_one (x y : Point 2) :
    mirrorPair 0 (single x) (single y) = ![x,mirror y] := by
  funext i
  fin_cases i
  · exact mirror_twice x
  · rfl

theorem Chart.cauchy (h : Chart K) {y : Config 2 3} (hy : Positive 0 y) :
    ∃ C : ℝ, ∀ (n : ℕ) (u : Fin n → Point 2) (w : Fin n → ℝ), (∀ i, u i 0 < 0) →
      (∑ i, w i * four K ![u i,y 0,y 1,y 2]) ^ 2 ≤
        (∑ i, ∑ j, w i * w j * pair K (u i) (mirror (u j))) * C := by
  obtain ⟨H,hH,hH',v,hv⟩ := h.vectors
  refine ⟨‖v 3 y‖^2,fun n u w hu => ?_⟩
  have hi (i) : Positive 0 (single (u i)) :=
    ⟨fun _ => by simpa only [single,mirror_time,neg_pos] using hu i,fun _ _ _ => Subsingleton.elim _ _⟩
  refine weighted_cauchy (fun i => v 1 (single (u i))) (v 3 y) w _ _ ?_ ?_
  · intro i
    rw [hv _ _ _ _ (hi i) hy,one_three]
    rfl
  · intro i j
    rw [hv _ _ _ _ (hi i) (hi j),one_one]
    have hl : (fun _ : Fin 2 => (0 : Fin 2)) = ![0,0] := by funext k; fin_cases k <;> rfl
    unfold pair
    erw [← hl]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb
end
