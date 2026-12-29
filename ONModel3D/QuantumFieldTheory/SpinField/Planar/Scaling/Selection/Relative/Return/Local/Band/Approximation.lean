module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Clip

/-! After placing the actual conditional table at unit scale,
Lipschitz probes converge in the same ambient Hilbert space as the
magnetic field. Truncation then approximates any fixed product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band

open Critical Filter MeasureTheory Reference Stress
open Letter.Packet.Field
open Letter.Packet.Field.Plane.Vertex (place)
open Speed.Depth.Radial.Magnetic.Spin
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Fusion.Odd (Full)
open Stress.Fixed.Construction.Mesh.Root (embed)
open QFTInfra.Foundation (Point)
open scoped Classical Topology RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m n L : ℕ} {v : Model Q Δ m A}
    {ι : Type} [Fintype ι] {l : ι → Fin 2} {f : ι → RealTest}

open scoped NNReal
open Letter.Packet.Field.Plane.Vertex (preserving affine)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (raw)

namespace Signal

variable (s : Signal v l f)

local notation "μ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)

def output (N : ℕ) (g : (ι → ℝ) → ℝ) : Radial.Ambient Q :=
  place v.system 0 (Unity.mesh N) ((s.expected_mem N g).toLp _)

def placed (N : ℕ) (i : ι) :=
  place v.system 0 (Unity.mesh N) (s.field i N)

omit [Fintype ι] in
theorem placed_limit (i : ι) :
    Tendsto (fun N => s.placed N i) atTop (𝓝 (leg v.system (l i) (f i))) := s.limit i

variable {C : ℝ≥0} {g : (ι → ℝ) → ℝ}

theorem output_error (hg : LipschitzWith C g)
    (hy : ∀ N, MemLp (fun ω => g (fun i => s.placed N i ω)) 2 μ) :
    Tendsto (fun N => s.output N g - (hy N).toLp _) atTop (𝓝 0) := by
  obtain ⟨e,he,ht,h⟩ := s.draw_limit hg
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) ht
  have hp := preserving v.system 0 (Unity.mesh N)
  have hh : ⇑(s.output N g) =ᵐ[μ] (s.expected N g) ∘ affine Δ 0 (Unity.mesh N) :=
    (Lp.coeFn_compMeasurePreserving ((s.expected_mem N g).toLp _) hp).trans
      (hp.quasiMeasurePreserving.ae_eq_comp (s.expected_mem N g).coeFn_toLp)
  have hi (i : ι) : ⇑(s.placed N i) =ᵐ[μ] (s.field i N) ∘ affine Δ 0 (Unity.mesh N) :=
    Lp.coeFn_compMeasurePreserving _ hp
  have hbound : ∀ᵐ ω ∂μ, ‖(s.output N g - (hy N).toLp _) ω‖ ≤ e N := by
    filter_upwards [hh,ae_all_iff.mpr hi,(hy N).coeFn_toLp,
      Lp.coeFn_sub (s.output N g) ((hy N).toLp _),hp.quasiMeasurePreserving.ae (h N)]
      with ω hw hw' ht' hs he'
    simp only [hs,Pi.sub_apply,hw,ht',hw',Function.comp_apply]
    exact he'
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (he N) hbound

theorem output_limit (hg : LipschitzWith C g)
    (hxg : MemLp (fun ω : Field 2 => g (fun i => ω (componentTest (l i) (f i)))) 2 μ) :
    Tendsto (fun N => s.output N g) atTop (𝓝 (hxg.toLp _)) := by
  let X (i : ι) (ω : Field 2) := ω (componentTest (l i) (f i))
  have hx (i) : MemLp (X i) 2 μ :=
    (Lp.memLp (leg v.system (l i) (f i))).ae_eq (leg_ae v.system (l i) (f i))
  have hlim (i) : Tendsto (fun N => s.placed N i) atTop (𝓝 ((hx i).toLp _)) := by
    have e : (hx i).toLp _ = leg v.system (l i) (f i) :=
      Lp.ext ((hx i).coeFn_toLp.trans (leg_ae v.system (l i) (f i)).symm)
    rw [e]
    exact s.limit i
  have hy (N) : MemLp (fun ω => g (fun i => s.placed N i ω)) 2 μ :=
    lip_mem hg (fun i => Lp.memLp (s.placed N i))
  have h := (s.output_error hg hy).add (lip_limit hx hlim hg hxg hy)
  simpa only [sub_add_cancel,zero_add] using h

theorem product {k : ℕ} {l : Fin k → Fin 2} {f : Fin k → RealTest} (s : Signal v l f)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : (Fin k → ℝ) → ℝ, ∀ᶠ N in atTop,
      ‖s.output N g - raw v.system.regular.products (Block.mk k l f)‖ < δ := by
  let X (i : Fin k) (ω : Field 2) := ω (componentTest (l i) (f i))
  have hm := Stress.Shear.Net.Law.memLp_product v.system.regular.products
    (fun i => componentTest (l i) (f i))
  obtain ⟨C,g,hg,hxg,hclose⟩ := clip_product X (fun i => (continuous_eval_const _).measurable)
    hm hδ
  refine ⟨g,?_⟩
  exact ((s.output_limit hg hxg).sub_const (hm.toLp _)).norm.eventually (gt_mem_nhds hclose)

end Signal
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band
end
