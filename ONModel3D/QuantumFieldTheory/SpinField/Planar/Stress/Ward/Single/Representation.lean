module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Riesz
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Lie
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Eigen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.ResponseMode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Special

/-! The local charge as a Riesz vector in the purely magnetic space.
Its dilation, rotation and special conformal identities only use primary
covariance and conservation in the one-stress sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace WardFlux.Single

open QFTInfra.CFT Insertion.Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B t : ℝ}

variable {H : ScalarStressKernel 2 (Fin 2)} {u : Point 2} {n : ℕ} {x : Config 2 n}

/-- Uniformly bounded radial matrix elements with one marked magnetic point
and one stress. The exterior states live in the magnetic Hilbert space. -/
structure Representation (H G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) where
  joint : Fin 2 → Fin 3 → Fin 3 → Point 2 → Space H Δ
  bound : ∀ i a b, ∃ C : ℝ, 0 < C ∧ ∀ u, ‖joint i a b u‖ ≤ C
  read : ∀ {n} (i : Fin 2) (l : Fin n → Fin 2) {x : Config 2 n}, Good x →
    ∀ a b, ∀ u ∈ transition,
      ⟪joint i a b u, state H Δ l x⟫_ℝ = correlator G Δ i l (Matrix.single a b 1) u x

open Scaling NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {Z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K₀ : Kernel 2}

open Shear.Single (ordered)

theorem exists_representation (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S Z μ M W K₀ Δ) (B : ℝ) :
    Nonempty (Representation (magneticExtension K₀) (ordered K₀ Δ B) Δ) := by
  classical
  let H := magneticExtension K₀
  let G := ordered K₀ Δ B
  choose C hC hb using pairing_bound hν hS h B
  have hv (i : Fin 2) (a b : Fin 3) (z : Point 2) :
      ∃ v : Space H Δ, ‖v‖ ≤ C a b ∧ (z ∈ transition → ∀ w : Word,
        ⟪v, vector H Δ w⟫_ℝ = pairingValue G Δ i a b z w) := by
    by_cases hz : z ∈ transition
    · have he (p : Raw) :
          ‖lin (pairingValue G Δ i a b z) p‖ ≤ C a b * ‖lift H Δ p‖ := by
        rw [← lin_vector, lin_combine, lin_combine]
        simpa only [combine, smul_eq_mul, Real.norm_eq_abs] using
          hb a b i z hz (fun j : p.support => j.val) (fun j => p j.val)
      obtain ⟨v,hv,hr⟩ := riesz_word (hC a b).le he
      exact ⟨v,hv,fun _ => hr⟩
    exact ⟨0,by rw [norm_zero]; exact (hC a b).le, fun h => (hz h).elim⟩
  choose J hJ hr using hv
  refine ⟨⟨J, fun i a b => ⟨C a b, hC a b, hJ i a b⟩, ?_⟩⟩
  intro m i l y hy a b z hz
  rw [state, dite_eq_left hy]
  exact hr i a b z hz (hy.word l)

namespace Representation

open Fixed.Construction.Response (integrable_weight)

variable (R : Representation H G Δ)

def observed (i : Fin 2) (b : Fin 3) (v : Space H Δ) : Column :=
  fun a u => ⟪R.joint i a b u, v⟫_ℝ

def density (i : Fin 2) (a b : Fin 3) (v : Space H Δ) (u : Point 2) : ℝ :=
  normal a u * R.observed i b v a u

theorem density_bound (i : Fin 2) (a b : Fin 3) {C : ℝ}
    (hC : ∀ u, ‖R.joint i a b u‖ ≤ C) (v : Space H Δ) (u : Point 2) :
    ‖R.density i a b v u‖ ≤ ‖normal a u‖ * C * ‖v‖ := by
  rw [density, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))) (norm_nonneg _)

theorem density_word (hs : Conservation.Smooth G) (i : Fin 2) (a b : Fin 3) (w : Word) :
    Integrable (R.density i a b (vector H Δ w)) := by
  let F := fun z => correlator G Δ i w.label (Matrix.single a b 1) z w.point
  have hc : ∀ z ∈ tsupport (normal a), ContinuousAt F z := by
    intro z hz
    obtain ⟨hu,hr⟩ := transition_inside (normal_support _ hz)
    exact (correlator_smooth_of_smooth (Δ := Δ) hs w.good hu hr i w.label (Matrix.single a b 1)).continuousAt.comp
      (f := fun u => (u,w.point)) (continuousAt_id.prodMk continuousAt_const)
  refine (integrable_weight (normal_smooth a).continuous (normal_compact a) hc).congr
    (Eventually.of_forall fun z => ?_)
  rw [density, observed, mul_comm]
  by_cases hz : z ∈ transition
  · rw [vector_eq_state, R.read i w.label w.good a b z hz]
  simp only [normal_zero hz, mul_zero]

theorem density_integrable (hs : Conservation.Smooth G) (i : Fin 2) (a b : Fin 3)
    (v : Space H Δ) : Integrable (R.density i a b v) := by
  have hi (p : Raw) : Integrable (R.density i a b (lift H Δ p)) := by
    rw [← lin_vector, lin_combine]
    have h (j : p.support) (_ : j ∈ Finset.univ) :=
      (R.density_word hs i a b j.val).const_mul (p j.val)
    refine (integrable_finsetSum _ h).congr (Eventually.of_forall fun z => ?_)
    simp only [density, observed, combine, inner_sum, real_inner_smul_right, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨w,hw,ht⟩ := mem_closure_iff_seq_limit.mp (dense_lift H Δ v)
  have hm : AEStronglyMeasurable (R.density i a b v) volume := by
    refine aestronglyMeasurable_of_tendsto_ae (f := fun k => R.density i a b (w k))
      atTop ?_ (ae_of_all _ fun z => ?_)
    · intro k
      obtain ⟨p,hp⟩ := hw k
      rw [← hp]
      exact (hi p).aestronglyMeasurable
    exact (tendsto_const_nhds (x := R.joint i a b z) |>.inner ht).const_mul (normal a z)
  obtain ⟨C,_,hC⟩ := R.bound i a b
  have hn : Integrable (normal a) := (normal_smooth a).continuous.integrable_of_hasCompactSupport (normal_compact a)
  exact ((hn.norm.mul_const C).mul_const ‖v‖).mono' hm
    (ae_of_all _ (R.density_bound i a b hC v))

end Representation

end WardFlux.Single

namespace WardFlux.Single

open QFTInfra.CFT Insertion.Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B t : ℝ}

variable {H : ScalarStressKernel 2 (Fin 2)} {n : ℕ} {x : Config 2 n} {u : Point 2}

namespace Representation

variable (R : Representation H G Δ)

theorem observed_integrable (hg : Fields G) (i : Fin 2) (b : Fin 3) (v : Space H Δ) :
    Integrable (fun z => ∑ a, normal a z * R.observed i b v a z) :=
  integrable_finsetSum _ fun a _ => R.density_integrable hg.smooth i a b v

theorem observed_bound (hg : Fields G) (i : Fin 2) (b : Fin 3) :
    ∃ C : ℝ, ∀ v : Space H Δ, ‖flux (R.observed i b v)‖ ≤ C * ‖v‖ := by
  choose C _ hC using fun a => R.bound i a b
  refine ⟨∑ a, (∫ u, ‖normal a u‖) * C a, fun v => ?_⟩
  have he : flux (R.observed i b v) = -∑ a, ∫ u, R.density i a b v u :=
    congrArg Neg.neg (integral_finsetSum _ fun a _ => R.density_integrable hg.smooth i a b v)
  rw [he, norm_neg, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  have hi : Integrable (normal a) := (normal_smooth a).continuous.integrable_of_hasCompactSupport (normal_compact a)
  rw [← integral_mul_const, ← integral_mul_const]
  exact norm_integral_le_of_norm_le ((hi.norm.mul_const _).mul_const _)
    (ae_of_all _ (R.density_bound i a b (hC a) v))

theorem exists_charge (hg : Fields G) (i : Fin 2) (b : Fin 3) :
    ∃ v : Space H Δ, ∀ z, ⟪v,z⟫_ℝ = flux (R.observed i b z) := by
  let L : Space H Δ →ₗ[ℝ] ℝ :=
    { toFun := fun v => flux (R.observed i b v)
      map_add' := by
        intro v w
        simp only [flux, observed, inner_add_right, mul_add, Finset.sum_add_distrib]
        erw [integral_add (R.observed_integrable hg i b v) (R.observed_integrable hg i b w), neg_add]
        rfl
      map_smul' := by
        intro c v
        simp only [flux, observed, real_inner_smul_right, mul_left_comm _ c, ← Finset.mul_sum,
          integral_const_mul, RingHom.id_apply, smul_eq_mul, mul_neg] }
  obtain ⟨C,hC⟩ := R.observed_bound hg i b
  let F := L.mkContinuous C hC
  exact ⟨(InnerProductSpace.toDual ℝ _).symm F, fun _ => InnerProductSpace.toDual_symm_apply⟩

def charge (hg : Fields G) (i : Fin 2) (b : Fin 3) : Space H Δ :=
  Classical.choose (R.exists_charge hg i b)

theorem charge_inner (hg : Fields G) (i : Fin 2) (b : Fin 3) (v : Space H Δ) :
    ⟪R.charge hg i b, v⟫_ℝ = flux (R.observed i b v) :=
  Classical.choose_spec (R.exists_charge hg i b) v

theorem flux_physical (hg : Fields G) (i : Fin 2) (l : Fin n → Fin 2)
    (hx : Good x) (b : Fin 3) :
    flux (physical G Δ i l x b) = ⟪R.charge hg i b, state H Δ l x⟫_ℝ := by
  rw [R.charge_inner]
  exact flux_congr fun a z hz => (R.read i l hx a b z hz).symm

theorem joint_derivative (hc : H.IsConformal (fun _ => Δ)) (i : Fin 2) (a b : Fin 3)
    (hu : u ∈ transition) (l : Fin n → Fin 2) (hx : Good x) (v : Config 2 n) :
    ⟪R.joint i a b u, fderiv ℝ (state H Δ l) x v⟫_ℝ =
      fderiv ℝ (correlator G Δ i l (Matrix.single a b 1) u) x v := by
  have he : correlator G Δ i l (Matrix.single a b 1) u =ᶠ[𝓝 x]
      (fun z => ⟪R.joint i a b u, state H Δ l z⟫_ℝ) := by
    filter_upwards [hx.eventually] with z hz
    exact (R.read i l hz a b u hu).symm
  have hd := (hasFDerivAt_const (R.joint i a b u) x).inner ℝ (state_deriv hc l hx)
  rw [he.fderiv_eq, hd.fderiv]
  simp [fderivInnerCLM_apply]

theorem charge_transport (hg : Fields G) (i : Fin 2) (b : Fin 3) (w : Space H Δ)
    {v : Point 2 → Point 2} {c e : Column}
    (hv : ContDiff ℝ ∞ v) (hc : RegularColumn c) (hd : ClosedColumn c) (he : Admissible e)
    (h : ∀ a, ∀ z ∈ transition, R.observed i b w a z = transport v c a z + e a z) :
    ⟪R.charge hg i b, w⟫_ℝ = flux e := by
  have heq : flux (fun a z => R.observed i b w a z - e a z) =
      flux (R.observed i b w) - flux e := by
    simp only [flux, mul_sub, Finset.sum_sub_distrib,
      integral_sub (R.observed_integrable hg i b w) he.integrable]
    ring
  rw [R.charge_inner, ← sub_eq_zero, ← heq,
    flux_congr (d := transport v c) (fun a z hz => sub_eq_of_eq_add (h a z hz)),
    flux_transport hv hc hd]

end Representation

end WardFlux.Single

namespace WardFlux.Single

open QFTInfra.CFT Insertion.Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B t : ℝ}

variable {H : ScalarStressKernel 2 (Fin 2)} {n : ℕ} {x : Config 2 n} {u : Point 2}

namespace Representation

variable (R : Representation H G Δ)

open Motion (J_transpose)

theorem dilation (hc : H.IsConformal (fun _ => Δ))
    (hg : Fields G) (hp : G.IsPrimary (fun _ => Δ)) (i : Fin 2) (l : Fin n → Fin 2)
    (hx : Good x) (b : Fin 3) :
    ⟪R.charge hg i b, D H Δ l x⟫_ℝ = (1 + Δ) * ⟪R.charge hg i b, state H Δ l x⟫_ℝ := by
  have h₁ := hg.physical_regular (Δ := Δ) i l hx b
  have h₂ := hg.physical_closed (Δ := Δ) i l hx b
  rw [← R.flux_physical hg i l hx b, ← flux_const]
  refine R.charge_transport hg i b _ contDiff_id h₁ h₂ (h₁.admissible.scale continuous_const) ?_
  intro a z hz
  obtain ⟨hu,hr⟩ := transition_inside hz
  rw [transport_id]
  simp only [observed, D, inner_add_right, real_inner_smul_right,
    R.joint_derivative hc i a b hz l hx, R.read i l hx a b z hz]
  rw [dilation_correlator hp hg.smooth hx hu hr]
  unfold physical
  ring

private theorem rotate_sum (C : Fin 3 → Column) (j k b a : Fin 3) (u : Point 2) :
    (∑ t, jac (rotateField j k) u t b * C t a u) =
      (if b = j then 1 else 0) * C k a u - (if b = k then 1 else 0) * C j a u := by
  have he (t : Fin 3) : jac (rotateField j k) u t b * C t a u =
      (if t = k then (if b = j then 1 else 0) * C t a u else 0) -
      (if t = j then (if b = k then 1 else 0) * C t a u else 0) := by
    rw [jac_rotate, Motion.J, Matrix.neg_apply, Matrix.sub_apply,
      Matrix.single_apply, Matrix.single_apply]
    split_ifs <;> first | ring1 | grind
  simp only [he, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem observed_rotation (hc : H.IsConformal (fun _ => Δ))
    (hg : Fields G) (hp : G.IsPrimary (fun _ => Δ)) (hx : Good x)
    (hu : u ∈ transition) (i : Fin 2) (l : Fin n → Fin 2) (a b j k : Fin 3) :
    R.observed i b (M H Δ l x j k) a u =
      transport (rotateField j k) (physical G Δ i l x b) a u +
        ((if b = j then 1 else 0) * physical G Δ i l x k a u -
          (if b = k then 1 else 0) * physical G Δ i l x j a u) := by
  have hr (s t : Fin 3) : (-Motion.J j k) s t = -(-Motion.J j k) t s := by
    have h : Motion.J j k s t = -Motion.J j k t s :=
      congrArg (fun A : Tensor => A t s) (J_transpose j k)
    rw [Matrix.neg_apply, Matrix.neg_apply, h]
  have hv (s t : Fin 3) : jac (rotateField j k) u s t =
      (-Motion.J j k) s t + if s = t then 0 else 0 := by simp only [jac_rotate, ite_self, add_zero]
  have he := hg.transport_identity (Δ := Δ) hx hu i l a b (rotateField j k) (-Motion.J j k) 0 hr hv
  rw [rotate_sum, mul_zero, zero_mul, add_zero, neg_mul, mul_neg, neg_sub_neg] at he
  change ⟪R.joint i a b u,
    fderiv ℝ (state H Δ l) x (Insertion.Radial.angular x j k)⟫_ℝ = _
  rw [R.joint_derivative hc i a b hu l hx, rotation_correlator hp hg.smooth hg.stress hx
    (transition_inside hu).1 (transition_inside hu).2]
  rw [rotateField, map_neg] at he
  exact he

theorem rotation (hc : H.IsConformal (fun _ => Δ))
    (hg : Fields G) (hp : G.IsPrimary (fun _ => Δ)) (i : Fin 2)
    (l : Fin n → Fin 2) (hx : Good x) (b j k : Fin 3) :
    ⟪R.charge hg i b, M H Δ l x j k⟫_ℝ =
      (if b = j then ⟪R.charge hg i k, state H Δ l x⟫_ℝ else 0) -
      (if b = k then ⟪R.charge hg i j, state H Δ l x⟫_ℝ else 0) := by
  let C := physical G Δ i l x
  let V (d s : Fin 3) : Column := fun a u => (if b = d then 1 else 0) * C s a u
  have hV (d s : Fin 3) : Admissible (V d s) :=
    (hg.physical_regular i l hx s).admissible.scale continuous_const
  have he (d s : Fin 3) : flux (V d s) =
      if b = d then ⟪R.charge hg i s, state H Δ l x⟫_ℝ else 0 := by
    unfold V C
    rw [flux_const, R.flux_physical hg i l hx s]
    split <;> simp
  rw [← he j k, ← he k j, ← flux_sub (hV j k) (hV k j)]
  exact R.charge_transport hg i b _ (rotate_smooth j k)
    (hg.physical_regular (Δ := Δ) i l hx b) (hg.physical_closed i l hx b)
    ((hV j k).sub (hV k j)) (fun a _ h => R.observed_rotation hc hg hp hx h i l a b j k)

theorem observed_special (hc : H.IsConformal (fun _ => Δ))
    (hg : Fields G) (hp : G.IsPrimary (fun _ => Δ)) (hx : Good x)
    (hu : u ∈ transition) (i : Fin 2) (l : Fin n → Fin 2) (a b j : Fin 3) :
    R.observed i b (P H Δ l x j) a u =
      transport (fun z => specialField z j) (physical G Δ i l x b) a u +
        specialColumn (physical G Δ i l x) b j a u := by
  have hr (s t : Fin 3) : specialFrame u j s t = -specialFrame u j t s :=
    congrArg (fun A : Tensor => A t s) (Chart.specialFrame_skew j u)
  have he := hg.transport_identity (Δ := Δ) hx hu i l a b (fun z => specialField z j)
    (specialFrame u j) (2*u j) hr (jac_special j u)
  rw [special_sum, show (3:ℝ)*(2*u j) = 6*u j by ring] at he
  change ⟪R.joint i a b u,
    fderiv ℝ (state H Δ l) x (Insertion.Radial.translation n j)⟫_ℝ = _
  rw [R.joint_derivative hc i a b hu l hx, correlator_special_of_primary hp hg.smooth hg.stress hx
    (transition_inside hu).1 (transition_inside hu).2]
  exact he

theorem special (hc : H.IsConformal (fun _ => Δ))
    (hg : Fields G) (hp : G.IsPrimary (fun _ => Δ)) (i : Fin 2)
    (l : Fin n → Fin 2) (hx : Good x) (b j : Fin 3) :
    ⟪R.charge hg i b, P H Δ l x j⟫_ℝ =
      flux (specialColumn (physical G Δ i l x) b j) :=
  R.charge_transport hg i b _ (special_smooth j)
    (hg.physical_regular (Δ := Δ) i l hx b) (hg.physical_closed i l hx b)
    (special_admissible (fun t => (hg.physical_regular i l hx t).admissible) b j)
    (fun a _ h => R.observed_special hc hg hp hx h i l a b j)

end Representation

end WardFlux.Single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
