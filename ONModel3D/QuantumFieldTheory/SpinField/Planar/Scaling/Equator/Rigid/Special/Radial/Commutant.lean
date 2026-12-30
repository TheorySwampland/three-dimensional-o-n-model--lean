module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Double
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Average
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Invariant

/-! The local operators which commute with the symmetry group act
irreducibly up to this group: every operator which commutes with the group
commutes with the whole commutant of the invariant local operators. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Set
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact (openSquare openSquare_open)
open UniqueCFT.Geometry.Wedge (Motion)
open scoped InnerProductSpace Pointwise

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {j : E →ₗᵢ[ℂ] H} {D : VonNeumannAlgebra H}
  {A B V : H →L[ℂ] H}

/-- An operator which commutes with every motion fixing the magnetic image. -/
@[expose] def Symmetric (M : Set ℂ → VonNeumannAlgebra H) (j : E →ₗᵢ[ℂ] H) (A : H →L[ℂ] H) : Prop :=
  ∀ (u : stabilizer M j) x, u.val (A x) = A (u.val x)

/-- The local operators which are invariant under the symmetry group. -/
@[expose] def invariant (M : Set ℂ → VonNeumannAlgebra H) (j : E →ₗᵢ[ℂ] H) : Set (H →L[ℂ] H) :=
  {A | Local M A ∧ Symmetric M j A}

theorem Symmetric.adjoint (h : Symmetric M j A) : Symmetric M j A.adjoint := by
  intro u x
  refine ext_inner_right ℂ fun y => ?_
  have hu (a b : H) : ⟪u.val a,b⟫_ℂ = ⟪a,(u⁻¹).val b⟫_ℂ := by
    rw [← u.val.inner_map_map a]
    exact congrArg _ (u.val.apply_symm_apply b).symm
  rw [hu,ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left,hu,
    h u⁻¹ y]

theorem local_adjoint (h : Local M A) : Local M A.adjoint := by
  obtain ⟨C,ho,hb,hA⟩ := h
  exact ⟨C,ho,hb,star_mem hA⟩

theorem invariant_adjoint (h : A ∈ invariant M j) : A.adjoint ∈ invariant M j :=
  ⟨local_adjoint h.1,h.2.adjoint⟩

/-- An operator commuting with all bounded open regions is a scalar. -/
theorem scalar (h : Ambient Ω M) (hB : ∀ A, Local M A → A ∘L B = B ∘L A) :
    ∃ c : ℂ, B = c • (1 : H →L[ℂ] H) := by
  let T : VonNeumannAlgebra H :=
    { toStarSubalgebra := StarSubalgebra.centralizer ℂ {B}
      centralizer_centralizer' := Set.centralizer_centralizer_centralizer _ }
  have hT : M univ ≤ T := by
    refine h.generated.generate _ _ isOpen_univ fun z _ =>
      ⟨openSquare z 1,openSquare_open _ _,by simp [openSquare],fun A hA => ?_⟩
    have hA' : Local M A := ⟨_,openSquare_open _ _,square_bounded _ _,hA⟩
    change A ∈ (({B} : Set (H →L[ℂ] H)) ∪ star {B}).centralizer
    rintro X (rfl | hX)
    · exact (hB A hA').symm
    · have he : X = star B := by
        rw [← star_star X]
        exact congrArg star hX
      have hs := congrArg star (hB (star A) (local_adjoint hA'))
      change star (star A * B) = star (B * star A) at hs
      rwa [star_mul,star_mul,star_star,← he] at hs
  refine h.scalar B (VonNeumannAlgebra.mem_commutant_iff.mpr fun A hA => ?_)
  exact ((hT hA) B (Or.inl rfl)).symm

/-- The commutant of the invariant local operators consists of magnetic multipliers. -/
theorem commutant_mem (m : Magnetic Ω M j D) (h : Ambient Ω M)
    (hB : ∀ A ∈ invariant M j, A ∘L B = B ∘L A) : B ∈ D := by
  rw [← m.masa]
  refine m.localize B fun C ho hb A hA hD => ?_
  refine (hB A ⟨⟨C,ho,hb,hA⟩,fun u x => ?_⟩).symm
  rw [← m.masa] at hD
  exact DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hD _ (m.mem h u.property)) x

private theorem eig_close {z : H} (hz : z ∈ eig (stabilizer M j)) (hV : Symmetric M j V)
    (A : H →L[ℂ] H) (u : stabilizer M j) :
    ‖u.val (A (u.val.symm z)) - V z‖ ≤ ‖A z - V z‖ := by
  obtain ⟨c,hc⟩ := hz u⁻¹
  change u.val.symm z = c • z at hc
  have hu : V z = c • u.val (V z) := by
    rw [← map_smul,← map_smul,← hc,hV u,u.val.apply_symm_apply]
  have he : u.val (A (u.val.symm z)) - V z = c • u.val (A z - V z) := by
    rw [hc,map_smul,map_smul,map_sub,smul_sub,← hu]
  rw [he,norm_smul,u.val.norm_map]
  rcases eq_or_ne z 0 with rfl | hn
  · simp
  have hs : ‖c‖ * ‖z‖ = ‖z‖ := by rw [← norm_smul,← hc,u.val.symm.norm_map]
  rw [(mul_eq_right₀ (norm_ne_zero_iff.mpr hn)).mp hs,one_mul]

/-- Local operators approximate any bounded operator on two vectors at once. -/
private theorem approximate (h : Ambient Ω M) (V : H →L[ℂ] H) (z w : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ A, Local M A ∧ ‖A z - V z‖ ≤ ε ∧ ‖A w - V w‖ ≤ ε := by
  let L : Submodule ℂ (H →L[ℂ] H) :=
    { carrier := {A | Local M A}
      zero_mem' := by
        change Local M 0
        simpa only [zero_smul] using (Local.one M).smul 0
      add_mem' := fun ha hb => ha.add hb h.generated
      smul_mem' := fun c _ ha => ha.smul c }
  let f : (H →L[ℂ] H) →ₗ[ℂ] WithLp 2 (H × H) :=
    { toFun := fun A => WithLp.toLp 2 (A z,A w)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let K := (L.map f).topologicalClosure
  have hK (X : H →L[ℂ] H) (hX : X ∈ {A | Local M A}) (y) (hy : y ∈ K) : double X y ∈ K := by
    refine map_mem_closure (double X).continuous hy ?_
    rintro _ ⟨A,hA,rfl⟩
    exact ⟨X*A,Local.mul hX hA h.generated,rfl⟩
  have h₁ : f 1 ∈ K := subset_closure ⟨1,Local.one M,rfl⟩
  have hd := double_mem (V := V) (fun X hX => local_adjoint hX)
    (L.map f).isClosed_topologicalClosure hK (fun C hC => by
      obtain ⟨c,rfl⟩ := scalar h hC
      ext x
      exact map_smul V c x) h₁
  obtain ⟨_,⟨A,hA,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp hd ε hε
  rw [dist_comm,dist_eq_norm] at hd
  exact ⟨A,hA,(WithLp.norm_fst_le _ _).trans hd.le,
    (WithLp.norm_snd_le _ _).trans hd.le⟩

/-- Operators which commute with the symmetry group commute with the
commutant of its invariant local operators. -/
theorem Symmetric.commute (hV : Symmetric M j V) (m : Magnetic Ω M j D) (h : Ambient Ω M)
    (hB : ∀ A ∈ invariant M j, A ∘L B = B ∘L A) : V ∘L B = B ∘L V := by
  have hs : Symmetric M j B := fun u x => by
    have hm := commutant_mem m h hB
    rw [← m.masa] at hm
    exact (DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hm _
      (m.mem h u.property)) x)
  refine ContinuousLinearMap.ext_on (dense_eig _ (m.commutes h) (m.orbit h)) fun z hz => ?_
  have hw : B z ∈ eig (stabilizer M j) := fun u => by
    obtain ⟨c,hc⟩ := hz u
    exact ⟨c,by rw [hs u,hc,map_smul]⟩
  refine eq_of_forall_dist_le fun ε hε => ?_
  have hp : 0 < 1 + ‖B‖ := by positivity
  obtain ⟨A,⟨C,ho,hb,hA⟩,h₁,h₂⟩ := approximate h V z (B z) (div_pos hε hp)
  obtain ⟨A₀,hm,hi,hc⟩ := average m h ho hb hA
  have ha := hc z (V z) _ fun u => (eig_close hz hV A u).trans h₁
  have hb' := hc (B z) (V (B z)) _ fun u => (eig_close hw hV A u).trans h₂
  have he : A₀ (B z) = B (A₀ z) := DFunLike.congr_fun (hB A₀ ⟨⟨C,ho,hb,hm⟩,hi⟩) z
  change dist (V (B z)) (B (V z)) ≤ ε
  calc
    _ ≤ dist (V (B z)) (A₀ (B z)) + dist (A₀ (B z)) (B (V z)) := dist_triangle ..
    _ ≤ ε/(1+‖B‖) + ‖B‖*(ε/(1+‖B‖)) := by
      refine add_le_add (by rwa [dist_comm,dist_eq_norm]) ?_
      rw [he,dist_eq_norm,← map_sub]
      exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
    _ = ε := by field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
