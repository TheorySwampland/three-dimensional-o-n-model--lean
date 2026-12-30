module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Identify.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Reading.Series
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Reading.Series

/-! The signed drift correction preserves probe identification even
when its coefficients are represented separately on each visit sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Identify

open Filter Network Critical NonGaussian
open QFTInfra.Foundation (Point Config radius)
open Equator.Rigid (Measured axialUnit normalizedKernel Growth)
open scoped Topology
open Asymptotics Selection.Path Selection.Path.Series

variable {X G K V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter ℕ} {d : ℕ → X}

theorem correction_bound {c : Family ℕ X (G →L[ℝ] V)}
    {U : Family ℕ X (X →L[ℝ] K)} {z t : ℕ → V}
    (J : K →L[ℝ] G) (hc : Meet.BoundedCoeff l c) (hU : Meet.BoundedCoeff l U)
    (he : ∀ᶠ n in l, t n + origin (c n) (J (origin (U n) (d n))) = z n) :
    (fun n => z n - t n) =O[l] d := by
  have hb : (fun n => origin (c n)) =O[l] fun _ => (1:ℝ) := by
    simpa only [pow_zero] using! hc.term_le 0 (fun _ => (0:X))
  have hv : (fun n => origin (U n)) =O[l] fun _ => (1:ℝ) := by
    simpa only [pow_zero] using! hU.term_le 0 (fun _ => (0:X))
  have hf := Meet.apply_bound hv (isBigO_refl d l).norm_right
  have hg := Meet.apply_bound hb ((J.isBigO_comp _ _).trans hf)
  simp only [one_mul,isBigO_norm_right] at hg
  refine hg.congr' ?_ EventuallyEq.rfl
  filter_upwards [he] with n hn
  rw [← hn,add_sub_cancel_left]

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {κ : Type*} {F : Flow.Frame κ} {β s₀ ℓ : ℝ}
    {z t : ℕ → Table.Map F.Tone} {o : Table.Map F.Tone}
    {hν : IsFreeBoundaryState betaChi ν}

theorem Reads.identifies_outer (h : Reads hν F β (mesh s₀ ℓ) t)
    (hS : IsRawField S) (hp : p ≠ 0) (hw : Measured ν S p)
    (hQ : Q ∈ clusterLaws ν S p) (hℓ : 0 < ℓ)
    (hlocal : ∃ r : ℕ → X, Tendsto r atTop (𝓝 0) ∧ r =ᶠ[visit ν S p Q s₀ ℓ] d)
    (J : K →L[ℝ] G)
    (hvis : ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
      HasFieldLimit atTop (fun j => law ν S (probeUnit ν S p) (mesh s₀ ℓ (σ j))) Q →
      ∃ (c : Family ℕ X (G →L[ℝ] Table.Map F.Tone)) (U : Family ℕ X (X →L[ℝ] K)),
        Meet.BoundedCoeff (map σ atTop) c ∧ Meet.BoundedCoeff (map σ atTop) U ∧
        Tendsto t (map σ atTop) (𝓝 o) ∧
        ∀ᶠ n in map σ atTop, t n + origin (c n) (J (origin (U n) (d n))) = z n) :
    Chain.Scale.Cap.Identifies ν S p Q s₀ ℓ z o := by
  let f := visit ν S p Q s₀ ℓ
  have hm := vanishing_mesh s₀ hℓ
  have : f.IsCountablyGenerated := probe_visit_countablyGenerated hν hS hp hm Q
  have hv (σ : ℕ → ℕ) (hσ : Tendsto σ atTop f) :
      (fun n => z n - t n) =O[map σ atTop] d ∧ Tendsto t (map σ atTop) (𝓝 o) := by
    obtain ⟨ht,hl⟩ := (tendsto_probe_visit_iff hν hS hp hm).mp hσ
    obtain ⟨c,U,hc,hU,ht',he⟩ := hvis σ ht hl
    exact ⟨correction_bound J hc hU he,ht'⟩
  have hc : (fun n => z n - t n) =O[f] d :=
    isBigO_norm_right.mp (Radial.Reading.uniform fun σ hσ => (hv σ hσ).1.norm_right)
  refine h.identifies_of_local hS hp hw hQ hℓ hlocal hc ?_
  have ht : Tendsto t f (𝓝 o) :=
    tendsto_of_seq_tendsto fun σ hσ => tendsto_map'_iff.mp (hv σ hσ).2
  obtain ⟨r,hr,he⟩ := hlocal
  have hd : Tendsto d f (𝓝 0) := (hr.mono_left inf_le_left).congr' he
  simpa only [sub_add_cancel,zero_add] using! (hc.trans_tendsto hd).add ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Identify
end
