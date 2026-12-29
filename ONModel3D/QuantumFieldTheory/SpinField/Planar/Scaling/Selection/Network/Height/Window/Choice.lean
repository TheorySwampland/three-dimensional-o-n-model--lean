module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Window.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Window.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Continuity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Cylinder
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Translate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import Mathlib.Tactic.Linarith

/-! Smooth outer tables. Every reading outside the unit ball is close to
one with quadratic second differences, and this passes to its values on
the lattice under lattice translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Window

open Critical MeasureTheory Filter QFTInfra.Foundation
open Equator.Rigid (normalizedLaw)
open Recovery.Strong.Exterior (Cylinder)
open Recovery.Strong.Magnetic (info info_le)
open Recovery.Layer.Match.Sphere (unit)
open Letter.Packet.Field.Radial (System Ambient outward outward_norm)
open Letter.Packet.Field.Plane (chamber remote remote_mem strong_move)
open Letter.Packet.Field.Annulus (move measurable_move move_preserving)
open Uniqueness.Rank.Radial.Wall.Read (space)
open InnerProductSpace (rankOne norm_rankOne)
open ContinuousLinearMap (adjoint)
open scoped Topology

variable {Q : FieldLaw 2} {Δ : ℝ} (s : System Q Δ)

private theorem dist_square {x y : Ambient Q} {f g : Field 2 → ℝ}
    (hx : ⇑x =ᵐ[(normalizedLaw Q).toMeasure] f) (hy : ⇑y =ᵐ[(normalizedLaw Q).toMeasure] g) :
    ‖x-y‖^2 = ∫ ω, (f ω - g ω)^2 ∂(normalizedLaw Q).toMeasure := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub x y,hx,hy] with ω h₁ h₂ h₃
  rw [Real.inner_apply,h₁,Pi.sub_apply,h₂,h₃,sq]

private theorem modulus (h : Ambient Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ d > (0 : ℝ), ∀ v : Point 2, ‖v‖ ≤ d →
      ‖Lp.compMeasurePreservingₗᵢ ℝ (move v) (move_preserving s.normalized v) h - h‖ ≤ ε := by
  by_contra! hn
  have hu (n : ℕ) : 0 < 1/((n:ℝ)+1) := by positivity
  choose v hv hv' using fun n => hn _ (hu n)
  have ht : Tendsto v atTop (𝓝 0) :=
    squeeze_zero_norm hv tendsto_one_div_add_atTop_nhds_zero_nat
  have hl := (tendsto_iff_norm_sub_tendsto_zero.mp (strong_move s ht h)).eventually_lt_const hε
  obtain ⟨n,hn⟩ := hl.exists
  exact (hv' n).not_gt hn

theorem exists_bent (Y : readings (remote 0 unit)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Z : readings (remote 0 unit), Bent Z.val ∧ ‖outer s Z - outer s Y‖ ≤ ε := by
  have hε' := half_pos hε
  obtain ⟨H,hH,hd⟩ := Uniqueness.Rank.Radial.Wall.approximate (ambient_reads Q Y) hε'
  let F : readings (remote 0 unit) := ⟨H,cylinder_mem hH⟩
  have he : ambient Q _ F = Thermal.Bond.probe (normalizedLaw Q) H :=
    Lp.ext ((ambient_ae Q F).trans
      (BoundedContinuousFunction.coeFn_toLp 2 (normalizedLaw Q).toMeasure ℝ H).symm)
  have ho : IsOpen (remote 0 unit) :=
    isOpen_lt continuous_const (Collision.radius_continuous.comp (continuous_id.sub continuous_const))
  obtain ⟨d₀,hd₀,hm⟩ := margin ho hH
  obtain ⟨d₁,hd₁,hc⟩ := modulus s (ambient Q _ F) hε'
  obtain ⟨w⟩ := exists_weight (lt_min hd₀ hd₁)
  let Z : readings (remote 0 unit) :=
    ⟨average w H,average_mem w hH fun v hv => hm v (hv.trans (min_le_left _ _))⟩
  refine ⟨Z,average_bent w hH,?_⟩
  obtain ⟨C,hC,hb⟩ := hH.bounded
  have hZ : ‖ambient Q _ Z - ambient Q _ F‖ ≤ ε/2 := by
    refine le_of_sq_le_sq ?_ hε'.le
    rw [dist_square (ambient_ae Q Z) (ambient_ae Q F)]
    have hk : Measurable (Function.uncurry fun (v : Point 2) (ω : Field 2) =>
        H (move v ω) - H ω) :=
      (measurable_uncurry_of_continuous_of_measurable (u := fun v ω => H (move v ω))
        (continuous_orbit hH.continuous) fun v =>
          hH.continuous.measurable.comp (measurable_move v)).sub
        (hH.continuous.measurable.comp measurable_snd)
    have hs (v ω) : |H (move v ω) - H ω| ≤ C+C :=
      (abs_sub _ _).trans (add_le_add (hb _) (hb _))
    have hwi : Integrable ⇑w.f := w.f.continuous.integrable_of_hasCompactSupport w.compact
    have hle := square_mean (ρ := (normalizedLaw Q).toMeasure) w hk hs
    have h₀ : (∫ ω, (∫ v, w.f v * (H (move v ω) - H ω))^2 ∂(normalizedLaw Q).toMeasure) =
        ∫ ω, (Z.val ω - F.val ω)^2 ∂(normalizedLaw Q).toMeasure := by
      refine integral_congr_ae (.of_forall fun ω => ?_)
      have h₁ : Integrable (fun v => w.f v * H (move v ω)) :=
        hwi.mul_bdd (c := C) (continuous_orbit hH.continuous ω).aestronglyMeasurable
          (.of_forall fun _ => hb _)
      simp only [mul_sub]
      rw [integral_sub h₁ (hwi.mul_const _),integral_mul_const,w.total,one_mul]
      rfl
    rw [h₀] at hle
    refine hle.trans ?_
    have hv (v : Point 2) : w.f v * ∫ ω, (H (move v ω) - H ω)^2 ∂(normalizedLaw Q).toMeasure ≤
        w.f v * (ε/2)^2 := by
      by_cases hz : w.f v = 0
      · rw [hz,zero_mul,zero_mul]
      refine mul_le_mul_of_nonneg_left ?_ (w.nonneg v)
      have hp := move_preserving s.normalized v
      have h₁ := dist_square (x := Lp.compMeasurePreservingₗᵢ ℝ (move v) hp (ambient Q _ F))
        ((Lp.coeFn_compMeasurePreserving _ hp).trans
          (hp.quasiMeasurePreserving.ae_eq_comp (ambient_ae Q F))) (ambient_ae Q F)
      refine (le_of_eq h₁.symm).trans ?_
      exact pow_le_pow_left₀ (norm_nonneg _)
        (hc v ((w.small v hz).trans (min_le_right _ _))) 2
    refine (integral_mono_of_nonneg (.of_forall fun v => mul_nonneg (w.nonneg v)
      (integral_nonneg fun ω => sq_nonneg _)) (hwi.mul_const _) (.of_forall hv)).trans_eq ?_
    rw [integral_mul_const,w.total,one_mul]
  have hF : ‖ambient Q _ F - ambient Q _ Y‖ ≤ ε/2 := by
    rw [he,norm_sub_rev,← dist_eq_norm]
    exact hd.le
  rw [← map_sub]
  refine (outward_norm s 0 unit _).trans ?_
  change ‖ambient Q _ (Z-Y)‖ ≤ ε
  rw [map_sub]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (ambient Q _ F) _).trans ?_
  exact (add_le_add hZ hF).trans_eq (add_halves ε)

variable {W : Submodule ℝ (space Q Δ)} [FiniteDimensional ℝ W]
    {κ : Type} [Fintype κ] (e : OrthonormalBasis κ ℝ W) {c : Spacing}

/-- The table of the preceding choice with smooth outer readings. -/
theorem prepare_smooth (hc : c.val ≤ 1) :
    ∃ X : κ → readings (chamber 0 c),
      let f := synth e (inner s hc ∘ X)
      W.orthogonalProjectionOnto.comp f = 1 ∧ ‖f‖ ≤ 2 ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1/8 → ∃ Y : κ → readings (remote 0 unit),
        let g := adjoint (synth e (outer s ∘ Y))
        (∀ i, Bent (Y i).val) ∧
        ‖g - W.orthogonalProjectionOnto‖ ≤ δ ∧ ‖g‖ ≤ 2 ∧ ‖g.comp f - 1‖ ≤ 1/4 := by
  obtain ⟨X,hX,hf,h⟩ := prepare e s hc
  refine ⟨X,hX,hf,fun δ hδ hδ' => ?_⟩
  obtain ⟨Y₀,hY₀,_⟩ := h (δ/2) (half_pos hδ) (by linarith only [hδ,hδ'])
  let η := δ/2/((Fintype.card κ : ℝ)+1)
  have hη : 0 < η := by unfold η; positivity
  choose Y hY hY' using fun i => exists_bent s (Y₀ i) hη
  have hd : ‖synth e (outer s ∘ Y) - synth e (outer s ∘ Y₀)‖ ≤ δ/2 := by
    rw [synth,synth,← Finset.sum_sub_distrib]
    refine (norm_sum_le Finset.univ (fun i => rankOne ℝ ((outer s ∘ Y) i) (e i) -
      rankOne ℝ ((outer s ∘ Y₀) i) (e i))).trans
        ((Finset.sum_le_sum (g := fun _ => η) fun i _ => ?_).trans ?_)
    · rw [← sub_apply,← map_sub,norm_rankOne,e.orthonormal.1,mul_one]
      exact hY' i
    · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le).trans_eq
        (mul_div_cancel₀ (δ/2) (by positivity))
  have hg : ‖adjoint (synth e (outer s ∘ Y)) - W.orthogonalProjectionOnto‖ ≤ δ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (adjoint (synth e (outer s ∘ Y₀))) _).trans ?_
    rw [← dist_eq_norm_sub (adjoint (synth e (outer s ∘ Y))),adjoint.isometry.dist_eq,
      dist_eq_norm_sub]
    exact (add_le_add hd hY₀).trans_eq (add_halves δ)
  refine ⟨Y,hY,hg,?_,Eliminate.gram hX hf (hg.trans hδ')⟩
  have h₁ := norm_add_le (adjoint (synth e (outer s ∘ Y)) - W.orthogonalProjectionOnto)
    W.orthogonalProjectionOnto
  rw [sub_add_cancel] at h₁
  linarith only [h₁,hg,hδ',W.orthogonalProjectionOnto_norm_le]

/-- On the lattice the translation is measured in units of the mesh. -/
theorem Bent.lattice {S : LatticeFamily} (hS : IsRawField S) (z : Spacing → Spacing)
    {V : Set (Point 2)} {Y : readings V} (h : Bent Y.val) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (a : Spacing) (σ : SpinConfiguration 2) (x : Site),
      |(outside hS z a Y).val (StatisticalMechanics.shift x σ) +
        (outside hS z a Y).val (StatisticalMechanics.shift (-x) σ) -
          2 * (outside hS z a Y).val σ| ≤ D * (a.val * ‖x‖)^2 := by
  obtain ⟨D,hD,h⟩ := h
  refine ⟨D,hD,fun a σ x => ?_⟩
  have hx : Recovery.location a (-x) = -Recovery.location a x := by
    funext i
    simp [Recovery.location]
  have hn : ‖Recovery.location a x‖ ≤ a.val * ‖x‖ := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg a.property.le (norm_nonneg _))).mpr fun i => ?_
    rw [Recovery.location,norm_mul,Real.norm_of_nonneg a.property.le]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) a.property.le
  have h' := h (Recovery.Strong.Mesh.field S z a σ) (Recovery.location a x)
  rw [← hx,← Recovery.Plane.Embedding.translate_field hS,
    ← Recovery.Plane.Embedding.translate_field hS] at h'
  exact h'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) hD)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Window
end
