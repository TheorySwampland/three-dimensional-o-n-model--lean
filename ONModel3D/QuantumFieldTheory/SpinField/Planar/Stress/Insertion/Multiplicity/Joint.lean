module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Quadratic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Residual

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! Scale the matrix element of a marked magnetic leg with the stress
inside the unit ball. Its dyadic exponent is the magnetic dimension. -/

open WardFlux WardFlux.Single
open ScalarStressKernel

variable {G H : ScalarStressKernel 2 (Fin 2)} {Δ t : ℝ} {u : Point 2}
    {n : ℕ} {x : Point 2} {y : Config 2 n}

theorem entry_scale (hp : G.IsPrimary (fun _ => Δ)) (ht : 0 < t)
    (l : Fin n → Fin 2) (hx : Function.Injective (Fin.cons x y)) (a b : Fin 3) :
    entry G l (t • y) a b (t • x) =
      t ^ (-(3 + (n:ℝ)*Δ)) * entry G l y a b x :=
  scale_stress hp ht l hx (Matrix.single a b 1)

theorem marked_config (ht : 0 < t) (w : Word) :
    t • (Fin.cons (0 : Point 2) (inversion ∘ (t • w.point)) : Config 2 (w.length+1)) =
      Fin.cons (0 : Point 2) w.outer := by
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    simp only [Pi.smul_apply,Fin.cons_succ,Function.comp_apply,inv_scale ht,
      smul_inv_smul₀ ht.ne']
    rfl

theorem joint_entry (hc : H.IsConformal (fun _ => Δ)) (hb : BoundedOrbit H Δ)
    (hp : G.IsPrimary (fun _ => Δ)) (R : Representation H G Δ)
    (i : Fin 2) (a b : Fin 3) (hu : u ∈ transition) (ht : UnitRadius t) (w : Word) :
    ⟪R.joint i a b u,flow H Δ t (vector H Δ w)⟫_ℝ =
      t^Δ * ((w.scale Δ)⁻¹ * (t^3 * entry G (Fin.cons i w.label)
        (Fin.cons 0 w.outer) a b (t • u))) := by
  obtain ⟨hu₀,hu₁⟩ := transition_inside hu
  have hx := w.good.shrink ht.1 ht.2
  have hd := double_distinct hu₀ hu₁ hx
  have he := entry_scale hp ht.1 (Fin.cons i w.label) hd a b
  rw [marked_config ht.1 w] at he
  rw [vector_eq_state,flow_state hc hb ht _ w.good,real_inner_smul_right,
    R.read i _ hx a b u hu,he,correlator,entry,Fin.comp_cons]
  change energy Δ w.length t * ((size Δ (t • w.point))⁻¹ * _) = _
  have he' : 3 + ((w.length + 1 : ℕ):ℝ) * Δ = 3 + Δ + (w.length : ℝ)*Δ := by
    push_cast
    ring
  rw [size_scale Δ ht.1,he',Real.rpow_neg ht.1.le,Real.rpow_add ht.1,Real.rpow_add ht.1,
    show t^(3:ℝ) = t^(3:ℕ) by norm_num,energy_eq _ _ ht.1]
  have hn := (Real.rpow_pos_of_pos ht.1 ((w.length:ℝ)*Δ)).ne'
  have hd := (Real.rpow_pos_of_pos ht.1 Δ).ne'
  have ht' := ht.1.ne'
  have hw : size Δ w.point = w.scale Δ := rfl
  rw [hw]
  field_simp

theorem marked_uniform (hs : ScaledBound G)
    (i : Fin 2) (a b : Fin 3) (hu : u ∈ transition) (w : Word) :
    ∃ C : ℝ, ∀ᶠ k in atTop,
      |width k ^ 3 * entry G (Fin.cons i w.label) (Fin.cons 0 w.outer)
        a b (width k • u)| ≤ C := by
  let y : Config 2 (w.length+1) := Fin.cons 0 w.outer
  have hd : Function.Injective y := single_distinct (by simp [radius]) w.good
  obtain ⟨j,hj⟩ := (apart_eventually (isCompact_singleton (x := y))
    (by simpa using hd)).exists
  obtain ⟨v,hv,hve⟩ := unit_coordinate (k := 4) (p := 0) hu
  rw [zero_add] at hve
  obtain ⟨C,hC⟩ := hs j (Fin.cons i w.label) 0 a b
  refine ⟨C/(width 4)^3,?_⟩
  filter_upwards [eventually_ge_atTop j] with k hk
  have hw : width (k+4) = width k * width 4 := by rw [width,pow_add,mul_inv]; rfl
  have h₀ := hC (k+4) (by omega) y (hj y rfl) v hv
  have hy : y 0 = 0 := Fin.cons_zero ..
  rw [scaledEntry,hy,zero_add,hw,← smul_smul,hve,mul_pow,mul_right_comm,abs_mul,
    abs_of_pos (pow_pos (width_pos 4) 3)] at h₀
  exact (le_div_iff₀ (pow_pos (width_pos 4) 3)).mpr h₀

theorem joint_power (hc : H.IsConformal (fun _ => Δ)) (hb : BoundedOrbit H Δ)
    (hp : G.IsPrimary (fun _ => Δ)) (hs : ScaledBound G) (R : Representation H G Δ)
    (i : Fin 2) (a b : Fin 3) (hu : u ∈ transition) (w : Word) :
    PowerBound (R.joint i a b u) (vector H Δ w) Δ := by
  obtain ⟨C,hC⟩ := marked_uniform hs i a b hu w
  refine ⟨(w.scale Δ)⁻¹ * C,?_⟩
  filter_upwards [hC] with k hk
  rw [joint_entry hc hb hp R i a b hu (width_valid k),abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (width_pos k) _),abs_mul,
    abs_of_pos (inv_pos.mpr (w.scale_pos Δ)),mul_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hk (inv_pos.mpr (w.scale_pos Δ)).le)
    (Real.rpow_nonneg (width_pos k).le _)

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
