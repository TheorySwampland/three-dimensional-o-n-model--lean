module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Phase

/-! Vectors of compact Euclidean tests. At points of ordered heights the boosted
Euclidean exponential is rapidly decreasing on the spectral cone. The vector
with this kernel is holomorphic in the complex boost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Complex Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.WightmanAxiom Set
open UniqueCFT.GNS (flatPoint tailMomentum dual_of_tailMomentum)
open UniqueCFT.GNS.Spectrum.Wick (physics physics_apply)
open UniqueCFT.Modular.Bisognano

variable {n : ℕ}

/-- Points whose heights stay ordered during the rotation up to the angle. -/
structure Chamber (K : Set (Config 2 n)) (α : ℝ) : Prop where
  compact : IsCompact K
  first : ∀ y ∈ K, ∀ θ ∈ Icc 0 α, ∀ i, 0 ≤ height θ (y i)
  mono : ∀ y ∈ K, ∀ θ ∈ Icc 0 α, ∀ i j, i < j → height θ (y i) ≤ height θ (y j)

/-- The closed strip of boosts. -/
def strip (α : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ z.im ≤ α}

theorem strip_closed (α : ℝ) : IsClosed (strip α) :=
  (isClosed_le continuous_const continuous_im).inter (isClosed_le continuous_im continuous_const)

def flatten (g : Test 2 n) : SchwartzMap (Flat (n * (2+1))) ℂ :=
  _root_.flattenSchwartzNPoint (d := 2) g

theorem flatten_apply (g : Test 2 n) (y : Config 2 n) :
    flatten g (flattenCLEquivReal n (2+1) y) = g y := by
  rw [flatten,_root_.flattenSchwartzNPoint_apply,ContinuousLinearEquiv.symm_apply_apply]

theorem flatten_amplitude {K : Set (Config 2 n)} (hK : IsCompact K) {g : Test 2 n}
    (hg : tsupport ⇑g ⊆ K) :
    Amplitude (flattenCLEquivReal n (2+1) '' K) (flatten g) := by
  have hk := hK.image (flattenCLEquivReal n (2+1)).continuous
  refine ⟨hk,(flatten g).smooth _,closure_minimal (fun x hx => ?_) hk.isClosed⟩
  obtain ⟨y,rfl⟩ := (flattenCLEquivReal n (2+1)).surjective x
  rw [Function.mem_support,flatten_apply] at hx
  exact ⟨y,hg (subset_closure hx),rfl⟩

/-- The boosted exponential of a test, cut off away from the cone. -/
def packet (K : Set (Config 2 n)) (g : Test 2 n) (z : ℂ) (p : Flat (n * (2+1))) : ℂ :=
  ((frequencyCutoff n).val p : ℂ) *
    (euclid n).transform (flattenCLEquivReal n (2+1) '' K) (flatten g) z p

theorem packet_rapid {K : Set (Config 2 n)} {α : ℝ} (hK : Chamber K α) {g : Test 2 n}
    (hg : tsupport ⇑g ⊆ K) : RapidFamily (packet K g) (strip α) := by
  have h : Packet (euclid n) (flattenCLEquivReal n (2+1) '' K) (thickening (spectral n)) (packet K g) :=
    Packet.atom (frequency_cutoff n) (flatten_amplitude hK.compact hg)
  refine ⟨h.smooth,h.jet_entire,fun D hD hS => h.jet_bound (control_thickening hD
    (flatten_amplitude hK.compact hg).compact (spectral_nonempty n) ?_)⟩
  rintro z hz p hp _ ⟨y,hy,rfl⟩
  have he (i : Fin n) : flatPoint (flattenCLEquivReal n (2+1) y) i = y i := by
    rw [UniqueCFT.GNS.flatPoint,ContinuousLinearEquiv.symm_apply_apply]
  refine euclid_sign hp (fun i => ?_) (fun i j hij => ?_)
  · rw [he]
    exact hK.first y hy _ (hS hz) i
  · rw [he,he]
    exact hK.mono y hy _ (hS hz) i j hij

/-- The boosted Euclidean exponential integral. -/
def laplace (g : Test 2 n) (z : ℂ) (p : Config 2 n) : ℂ :=
  ∫ y, g y * exp (I * ∑ i, ∑ j, (p i j : ℂ) * lifted z (y i) j)

theorem packet_value {K : Set (Config 2 n)} (hK : IsCompact K) {g : Test 2 n}
    (hg : tsupport ⇑g ⊆ K) (z : ℂ) {p : Config 2 n} (hp : p ∈ Momenta n) :
    packet K g z (flattenCLEquivReal n (2+1) p) = laplace g z p := by
  have hs : flattenCLEquivReal n (2+1) p ∈ spectral n := by
    refine dual_of_tailMomentum fun i => ?_
    rw [show flatPoint (flattenCLEquivReal n (2+1) p) = p from
      (flattenCLEquivReal n (2+1)).symm_apply_apply p]
    exact hp i
  rw [packet,cutoff_value _ hs,ofReal_one,one_mul,Phase.transform_full _ (flatten_amplitude hK hg),
    integral_flatten_change_of_variables,laplace]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [flatten_apply,Phase.plane,euclid_angle,mul_comm]
  simp only [UniqueCFT.GNS.flatPoint,ContinuousLinearEquiv.symm_apply_apply]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    (hr : J.IsRegular) (ha : ∀ i, J.adjoint i = i) (hw : J.Represents W)
    (hW : IsWightmanMultiplet W)

/-- The vector v has the joint kernel k on the spectral cone. -/
def Carries (l : Fin n → Fin 2) (k : Config 2 n → ℂ) (v : E) : Prop :=
  ∃ φ : Test 2 n, joint hr ha hw l φ = v ∧ ∀ p ∈ Momenta n, physics φ p = k p

include hW in
theorem Carries.unique {l : Fin n → Fin 2} {k k' : Config 2 n → ℂ} {v v' : E}
    (h : Carries hr ha hw l k v) (h' : Carries hr ha hw l k' v') (hk : EqOn k k' (Momenta n)) :
    v = v' := by
  obtain ⟨φ,rfl,hφ⟩ := h
  obtain ⟨ψ,rfl,hψ⟩ := h'
  exact joint_eq hr ha hw hW fun p hp => (hφ p hp).trans ((hk hp).trans (hψ p hp).symm)

theorem Carries.congr {l : Fin n → Fin 2} {k k' : Config 2 n → ℂ} {v : E}
    (h : Carries hr ha hw l k v) (hk : EqOn k k' (Momenta n)) : Carries hr ha hw l k' v := by
  obtain ⟨φ,hv,hφ⟩ := h
  exact ⟨φ,hv,fun p hp => (hφ p hp).trans (hk hp)⟩

/-- A compact Euclidean test in the chamber has a vector at every complex
boost of the strip, holomorphic inside and continuous up to the edges. -/
theorem exists_strip (l : Fin n → Fin 2) {K : Set (Config 2 n)} {α : ℝ} (hK : Chamber K α)
    {g : Test 2 n} (hg : tsupport ⇑g ⊆ K) :
    ∃ F : ℂ → E, DifferentiableOn ℂ F {z | 0 < z.im ∧ z.im < α} ∧ ContinuousOn F (strip α) ∧
      ∀ z ∈ strip α, Carries hr ha hw l (laplace g z) (F z) := by
  let R := packet_rapid hK hg
  let A := (joint hr ha hw l).comp (physicalTest n)
  refine ⟨fun z => A (R.test z),R.diff A ?_ fun z hz => ⟨hz.1.le,hz.2.le⟩,R.cont A (strip_closed α),
    fun z hz => ⟨physicalTest n (R.test z),rfl,fun p hp => ?_⟩⟩
  · exact (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)
  rw [physics_apply]
  have hf : OSReconstruction.flattenSchwartzNPoint (d := 2) (physicalTest n (R.test z)) =
      _root_.flattenSchwartzNPoint (d := 2) (physicalTest n (R.test z)) := by
    ext
    rfl
  rw [hf,physicalTest_fourier]
  exact (R.test_apply hz _).trans (packet_value hK.compact hg z hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
