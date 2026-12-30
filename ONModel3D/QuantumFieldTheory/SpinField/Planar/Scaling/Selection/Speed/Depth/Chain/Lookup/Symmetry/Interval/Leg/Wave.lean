module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.Calibrate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Marker.Word

/-! A normalized sine leg converges to the physical magnetic leg
in square mean. Its diagonal amplitude is positive on one frequency
interval, independently of the alphabet and the update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg

open Critical hiding word continuous_word
open Reference MeasureTheory Filter
open Reference.Observation (word sine_le continuous_word)
open Selection.Letter.Packet.Field.Radial (System Ambient)
open Selection.Letter.Packet.Field.Low (low_frequency)
open Depth.Radial.Magnetic.Spin (leg leg_ae)
open Equator.Rigid (normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Recovery.Layer.Match
open scoped Topology

variable {Q μ : FieldLaw 2} {Δ : ℝ} {ψ : RealTest} (s : System Q Δ)

include s in
theorem wave_mem (ψ : RealTest) (i : Fin 2) (ξ : ℝ) :
    MemLp (word ξ [componentTest i ψ]) 2 (normalizedLaw Q).toMeasure := by
  refine (Lp.memLp (leg s i ψ)).mono (continuous_word _ _).aestronglyMeasurable ?_
  filter_upwards [leg_ae s i ψ] with ω hω
  simp only [Real.norm_eq_abs,hω,word,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one]
  exact sine_le _ _

def wave (ψ : RealTest) (i : Fin 2) (ξ : ℝ) : Ambient Q :=
  (wave_mem s ψ i ξ).toLp _

theorem wave_ae (ψ : RealTest) (i : Fin 2) (ξ : ℝ) :
    wave s ψ i ξ =ᵐ[(normalizedLaw Q).toMeasure] word ξ [componentTest i ψ] :=
  (wave_mem s ψ i ξ).coeFn_toLp

theorem wave_zero (ψ : RealTest) (i : Fin 2) :
    wave s ψ i 0 = leg s i ψ := by
  apply Lp.ext
  filter_upwards [wave_ae s ψ i 0,leg_ae s i ψ] with ω hω hω'
  simp only [hω,hω',Observation.plain,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]

theorem wave_limit (ψ : RealTest) (i : Fin 2) :
    Tendsto (wave s ψ i) (𝓝[>] 0) (𝓝 (leg s i ψ)) := by
  rw [← wave_zero,tendsto_iff_norm_sub_tendsto_zero]
  exact (low_frequency s [componentTest i ψ]).congr fun ξ =>
    (Lp.norm_toLp _ ((wave_mem s ψ i ξ).sub (wave_mem s ψ i 0))).symm

theorem wave_positive (hp : Pack.Probe μ ψ) (c : Spacing) :
    ∃ z > (0:ℝ), ∀ ξ ∈ Set.Ioc (0:ℝ) z, ∀ i,
      0 < amplitude s i (wave s ψ i (ξ * (c.val / gain Q))) := by
  have hL := div_pos c.property s.positive
  have hf : Tendsto (fun ξ => ξ * (c.val / gain Q)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [zero_mul] using
        (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from
          tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (c.val / gain Q)
    filter_upwards [self_mem_nhdsWithin] with ξ hξ using mul_pos hξ hL
  have he : ∀ᶠ ξ : ℝ in 𝓝[>] 0, ∀ i, 0 < amplitude s i (wave s ψ i (ξ * (c.val / gain Q))) := by
    refine eventually_all.mpr fun i => ?_
    have ht := ((amplitude s i).continuous.tendsto _).comp ((wave_limit s ψ i).comp hf)
    rw [calibrate s hp] at ht
    exact ht.eventually (lt_mem_nhds (Letter.Packet.Field.Low.Window.integral_pos hp))
  obtain ⟨z,hz,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp he
  exact ⟨z,hz,fun _ hξ => h hξ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
end
