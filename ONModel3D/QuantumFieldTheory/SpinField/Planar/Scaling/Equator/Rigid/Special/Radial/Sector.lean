module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Rescale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Commutant
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Mean
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Mollify
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Dense
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A conserved local current which implements the time translation on the
operators fixed by the symmetry group implements it on all local operators. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Filter Set MeasureTheory UniqueCFT.Geometry.Wedge
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
open scoped Topology ContDiff InnerProductSpace

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {R : ℝ × ℂ → Motion H} {heat : ℝ → H →L[ℂ] H} {net : Set ℂ → VonNeumannAlgebra H}
    {A B : ℝ → VonNeumannAlgebra H} {Ω : H} {j : E →ₗᵢ[ℂ] H} {D : VonNeumannAlgebra H}
    {X : H →L[ℂ] H}

/-- Bounded plane regions and space-time regions around the origin contain each other. -/
structure Nested (R : ℝ × ℂ → Motion H) (net : Set ℂ → VonNeumannAlgebra H)
    (A : ℝ → VonNeumannAlgebra H) : Prop where
  absorb : ∀ C : Set ℂ, IsOpen C → Bornology.IsBounded C →
    ∃ r, 0 < r ∧ ∀ᶠ t in 𝓝 (0:ℝ), ∀ X ∈ net C, moved (time R) X t ∈ A r
  plane : ∀ r, 0 < r → ∃ C : Set ℂ, IsOpen C ∧ Bornology.IsBounded C ∧ A r ≤ net C

/-- The smooth local operators which commute with the symmetry group. -/
private def quiet (R : ℝ × ℂ → Motion H) (net : Set ℂ → VonNeumannAlgebra H)
    (A : ℝ → VonNeumannAlgebra H) (j : E →ₗᵢ[ℂ] H) : Set (H →L[ℂ] H) :=
  {Z | ∃ r, 0 < r ∧ Z ∈ smooth (time R) (A r) ∧ Symmetric net j Z}

variable (hU : Group (time R)) (hs : Strong (time R))
include hU hs

omit hs in
private theorem smear_symmetric (hs : Strong (time R)) (ht : ∀ (u : stabilizer net j) t v, u.val (time R t v) = time R t (u.val v))
    (hX : Symmetric net j X) {g : ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    Symmetric net j (smear hU hs X g hg hc) := by
  intro u v
  change u.val.toLinearIsometry.toContinuousLinearMap (∫ t, g t • moved (time R) X t v) =
    ∫ t, g t • moved (time R) X t (u.val v)
  rw [← ContinuousLinearMap.integral_comp_comm _ (hU.smear_integrable hs X hg hc v)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  refine (u.val.toLinearIsometry.toContinuousLinearMap.map_smul_of_tower (g t) _).trans
    (congrArg (g t • ·) ?_)
  have h (w : H) : u.val ((time R t).symm w) = (time R t).symm (u.val w) := by
    refine (time R t).injective ?_
    rw [← ht,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]
  change u.val (moved (time R) X t v) = moved (time R) X t (u.val v)
  simp only [moved,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  rw [ht,hX,h]

/-- An invariant operator of a bounded plane region is a strong limit of smooth ones. -/
private theorem quiet_close (hn : Nested R net A)
    (ht : ∀ (u : stabilizer net j) t v, u.val (time R t v) = time R t (u.val v))
    {C : Set ℂ} (ho : IsOpen C) (hb : Bornology.IsBounded C) :
    ∃ r, 0 < r ∧ ∀ X ∈ net C, Symmetric net j X → ∀ (F : Finset H) (ε : ℝ), 0 < ε →
      ∃ Z ∈ smooth (time R) (A r), Symmetric net j Z ∧ ∀ v ∈ F, ‖Z v - X v‖ ≤ ε := by
  obtain ⟨r,hr,hd⟩ := hn.absorb C ho hb
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hd
  refine ⟨r,hr,fun X hX hsym F ε hε => ?_⟩
  obtain ⟨g,hg,hc,hsupp,he⟩ := smear_close hU hs X hε (half_pos hδ) F
  refine ⟨_,smear_smooth hU hs hg hc ?_,smear_symmetric hU hs ht hsym hg.continuous hc,he⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (half_pos hδ)] with s hs' t hne
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hs'
  have h₁ := hsupp _ hne
  have h₂ : |t| < δ := by
    have := abs_add_le (t - s) s
    rw [sub_add_cancel] at this
    linarith
  exact hd (by rwa [Real.dist_eq,sub_zero]) X hX

variable {g : Germ R heat (Fin 3)} {hR : Shift R}
    {hT : ∀ a, 0 ≤ a → ∀ p v, heat a (R p v) = R p (heat a v)} {hc : Clock (time R) heat}
    (hL : Localized Ω (g.heated hR hT) hc (fun i : {r : ℝ // 0 < r} => A i.val)
      (fun i => B i.val) (fun i => window i.val i.property))

/-- The current on a cut-off vacuum has equal matrix elements on both sides. -/
private theorem mean_current (m : Magnetic Ω net j D) (h : Ambient Ω net) (hn : Nested R net A)
    (ht : ∀ (u : stabilizer net j) t v, u.val (time R t v) = time R t (u.val v))
    (hO : ∀ {r s}, 0 < r → r ≤ s → A r ≤ A s)
    (hf : ∀ i (u : stabilizer net j), u.val (hL.current.field i hL.current.base) =
      hL.current.field i hL.current.base)
    (h₀ : ∀ i, ∀ Z, Symmetric net j Z → ∀ hZ : Z ∈ hL.current.ops i,
      hL.current.defect hZ hL.current.base = 0)
    (i : {r : ℝ // 0 < r}) (X : H →L[ℂ] H) (hX : X ∈ hL.current.ops i) :
    ⟪Ω,X (hL.current.field i hL.current.base)⟫_ℂ = ⟪hL.current.field i hL.current.base,X Ω⟫_ℂ := by
  classical
  let K := hL.current
  have form {i : {r : ℝ // 0 < r}} {T : H →L[ℂ] H} (hT : T ∈ K.ops i) :
      ⟪Ω,T (K.field i K.base)⟫_ℂ - ⟪K.field i K.base,T Ω⟫_ℂ = ⟪Ω,K.defect hT K.base⟫_ℂ := by
    have h₁ := K.symmetric i K.base ⟨T Ω,K.stable hT _ K.vacuum⟩
    change _ = ⟪Ω,K.der T Ω - (K.field i ⟨T Ω,_⟩ - T (K.field i K.base))⟫_ℂ
    change ⟪Ω,K.field i ⟨T Ω,_⟩⟫_ℂ = ⟪K.field i K.base,T Ω⟫_ℂ at h₁
    rw [inner_sub_right,inner_sub_right,K.der_mean hT,h₁]
    ring
  obtain ⟨C,ho,hb,hC⟩ := hn.plane i.val i.property
  obtain ⟨T,hm,hsym,he⟩ := mean m h ho hb (hC (hL.group.mem_of_smooth hX))
  obtain ⟨r,hr,hq⟩ := quiet_close hU hs hn ht (j := j) ho hb
  let k : {r : ℝ // 0 < r} := ⟨max i.val r,lt_max_of_lt_left i.property⟩
  have hik : K.ops i ≤ K.ops k := smooth_mono (hO i.property (le_max_left _ _))
  have hrk : smooth (time R) (A r) ≤ K.ops k := smooth_mono (hO hr (le_max_right _ _))
  let t := K.field k K.base
  have hΩ (u : stabilizer net j) : u.val Ω = Ω := m.fixed u.property
  have hz : ⟪Ω,T t⟫_ℂ - ⟪t,T Ω⟫_ℂ = 0 := by
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_)
    let M := ‖Ω‖ + ‖t‖ + 1
    have hM : 0 < M := by positivity
    obtain ⟨Z,hZ,hZs,hcl⟩ := hq T hm hsym {Ω,t} (ε/M) (div_pos hε hM)
    have h₁ := form (hrk hZ)
    rw [h₀ k Z hZs (hrk hZ),inner_zero_right] at h₁
    have h₂ : ⟪Ω,T t⟫_ℂ - ⟪t,T Ω⟫_ℂ = ⟪t,Z Ω - T Ω⟫_ℂ - ⟪Ω,Z t - T t⟫_ℂ := by
      rw [inner_sub_right,inner_sub_right]
      linear_combination h₁
    rw [h₂,zero_add]
    refine (norm_sub_le _ _).trans ?_
    have h₃ := (norm_inner_le_norm (𝕜 := ℂ) t (Z Ω - T Ω)).trans
      (mul_le_mul_of_nonneg_left (hcl Ω (by simp)) (norm_nonneg _))
    have h₄ := (norm_inner_le_norm (𝕜 := ℂ) Ω (Z t - T t)).trans
      (mul_le_mul_of_nonneg_left (hcl t (by simp)) (norm_nonneg _))
    refine (add_le_add h₃ h₄).trans ?_
    rw [← add_mul,mul_div_assoc',div_le_iff₀ hM]
    have : (‖t‖ + ‖Ω‖) * ε ≤ M * ε := mul_le_mul_of_nonneg_right (by change _ ≤ ‖Ω‖ + ‖t‖ + 1; linarith) hε.le
    linarith
  have hx : ⟪Ω,X t⟫_ℂ - ⟪t,X Ω⟫_ℂ = 0 := by
    rw [← he t Ω (hf k) hΩ,← he Ω t hΩ (hf k)]
    exact hz
  refine sub_eq_zero.mp ?_
  rw [form hX,K.defect_same hX (hik hX),← form (hik hX)]
  exact hx

/-- The current of a conserved germ implements the time translation on every
smooth local operator, if it does so on the operators fixed by the symmetry group. -/
theorem Localized.implements (m : Magnetic Ω net j D) (h : Ambient Ω net) (hn : Nested R net A)
    (ht : ∀ (u : stabilizer net j) t v, u.val (time R t v) = time R t (u.val v))
    (hO : ∀ {r s}, 0 < r → r ≤ s → A r ≤ A s)
    (hf : ∀ i (u : stabilizer net j), u.val (hL.current.field i hL.current.base) =
      hL.current.field i hL.current.base)
    (h₀ : ∀ i, ∀ Z, Symmetric net j Z → ∀ hZ : Z ∈ hL.current.ops i,
      hL.current.defect hZ hL.current.base = 0)
    {V : Motion H} {q : ℝ} (d : Dilation g A Ω V q) (hq : q ≠ 1)
    (hV : Symmetric net j V.toLinearIsometry.toContinuousLinearMap)
    {i : {r : ℝ // 0 < r}} {X : H →L[ℂ] H} (hX : X ∈ hL.current.ops i) (v : hL.current.domain) :
    hL.current.defect hX v = 0 := by
  classical
  have : Nonempty {r : ℝ // 0 < r} := ⟨i⟩
  refine hL.current.implements (N := quiet R net A j)
    (V := V.toLinearIsometry.toContinuousLinearMap) (c := (q⁻¹ : ℂ)) ?_ ?_ ?_ ?_ ?_ V.injective ?_ ?_ hX v
  · rintro Z ⟨r,hr,hZ,hZs⟩
    exact ⟨r,hr,star_mem hZ,hZs.adjoint⟩
  · rintro Z ⟨r,hr,hZ,_⟩
    exact ⟨⟨r,hr⟩,hZ⟩
  · rintro k Z ⟨_,_,_,hZs⟩ hZ
    exact h₀ k Z hZs hZ
  · exact fun k Y hY => mean_current hU hs hL m h hn ht hO hf h₀ k Y hY
  · intro T hC
    refine hV.commute m h ?_
    rintro Y ⟨⟨C,ho,hb,hY⟩,hYs⟩
    obtain ⟨r,hr,hcl⟩ := quiet_close hU hs hn ht (j := j) ho hb
    ext w
    refine eq_of_forall_dist_le fun ε hε => ?_
    have hp : 0 < 1 + ‖T‖ := by positivity
    obtain ⟨Z,hZ,hZs,hcl⟩ := hcl Y hY hYs {w,T w} (ε/(1+‖T‖)) (div_pos hε hp)
    have he : Z (T w) = T (Z w) := DFunLike.congr_fun (hC Z ⟨r,hr,hZ,hZs⟩) w
    change dist (Y (T w)) (T (Y w)) ≤ ε
    calc
      _ ≤ dist (Y (T w)) (Z (T w)) + dist (Z (T w)) (T (Y w)) := dist_triangle ..
      _ ≤ ε/(1+‖T‖) + ‖T‖*(ε/(1+‖T‖)) := by
        refine add_le_add (by rw [dist_comm,dist_eq_norm]; exact hcl _ (by simp)) ?_
        rw [he,dist_eq_norm,← map_sub]
        exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hcl _ (by simp)) (norm_nonneg _))
      _ = ε := by field_simp
  · intro he
    have h₁ : ((q⁻¹ : ℝ) : ℂ) = ((1:ℝ) : ℂ) := by rw [Complex.ofReal_inv,he,Complex.ofReal_one]
    exact hq (inv_eq_one.mp (Complex.ofReal_injective h₁))
  · exact fun k Y hY => d.defect_scale hR hT hc hL k Y hY

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
