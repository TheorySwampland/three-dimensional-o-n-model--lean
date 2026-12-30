module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Pair.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Readout.Crowd

/-! A single enlarged fault wall and the resulting three-way intersection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Readout

open MeasureTheory Finset Reference Carrier
open NonGaussian Stress.Fixed Critical
open Recovery.Letter (Word Sensor)
open Recovery.Letter.Restart (Repeated)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Carrier.Spin (cellValue)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "moveBox" => StatisticalMechanics.move

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {f g a : (Site → A) → ℝ} {r u l s t ℓ : ℕ} {x y z : Site}
    {ν : ProbabilityMeasure Ω} {P : Sensor A 0 ℓ} {p : Letters A}
    {κ δ H U V : ℝ}

/-- After domination by the two earlier signals, a remote coarse
fault is estimated by three independent free charges. -/
theorem Endpoints.triple (h : Endpoints P l s U f) (hc : Wall.Cuts ν H)
    (hp : Reported ν p P κ δ) (ha : Charged P z t V a)
    (h₀ : 4*((s:ℝ)+t) < dist 0 z) (h₁ : 4*((s:ℝ)+t) < dist (pole l) z) :
    expect p (f*a) ≤ H^3 * (U^2 * V) := by
  obtain ⟨g,j,hg,hj,hfj⟩ := h.old
  have hdis := distant_sites h.distance
  have hda := disjoint_union_left.mpr ⟨distant_sites h₀,distant_sites h₁⟩
  have hmono : expect p (f*a) ≤ expect p ((g*j)*a) :=
    integral_mono (Spin.word_integrable (h.read.mul ha.read).support _)
      (Spin.word_integrable ((hg.read.mul hj.read).mul ha.read).support _)
      fun w => mul_le_mul_of_nonneg_right (hfj w) (ha.read.pos w)
  have he := (hg.read.mul hj.read).pair ha.read hda hp
  simp_rw [hg.read.value_mul hj.read hdis P] at he
  refine hmono.trans (he.trans_le ?_)
  refine (hc.triple hg.pos hj.pos ha.pos (distant_cubes ℓ h.distance)
    (distant_cubes ℓ h₀) (distant_cubes ℓ h₁) hg.localize hj.localize ha.localize).trans ?_
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ha.cost ha.localize.cost_nonneg
    (sq_nonneg U)) (pow_nonneg (zero_le_one.trans hc.one) _)
  rw [pow_two]
  exact mul_le_mul hg.cost hj.cost hj.localize.cost_nonneg hg.nonneg

theorem failure_charged (hν : IsFreeBoundaryState betaChi ν) {c : ℝ} (hc : 0 < c) :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∃ ε > (0:ℝ), ∀ {d : ℝ}, 0 < d → d ≤ ε →
    ∀ {m ℓ t : ℕ} {P : Sensor A 0 ℓ} {p q Q : Letters A} {κ δ θ : ℝ} {T : Word A m → ℝ},
      Reported ν Q P κ δ → Rare Q p q T θ d →
      r₀ ≤ Recovery.Layer.Band.Tree.combine m ℓ →
      2*Recovery.Layer.Band.Tree.combine m ℓ ≤ width ℓ*t →
      (Recovery.Layer.Band.Tree.combine m ℓ:ℝ)/(width ℓ*t:ℕ) ≤ d^c →
      ∀ z : Site, Charged P z t (d^(1/6:ℝ))
        (failure p q T θ (Real.sqrt d) ∘ Reference.shift z) := by
  obtain ⟨r₀,hr₀,ε,hε,h⟩ := Clump.free_bad hν hc
  refine ⟨r₀,hr₀,ε,hε,?_⟩
  intro d hd hd' m ℓ t P p q Q κ δ θ T hp hq hr ht he z
  have hm : m < t := by
    refine (Nat.mul_lt_mul_left (width_pos ℓ)).mp ?_
    have := Lift.le_combine ℓ m
    omega
  have hf := (failure_reads (p := p) (q := q) (T := T) (θ := θ)
    (δ := Real.sqrt d)).shift z
  have hb := hf.localize P le_rfl
  refine ⟨⟨m,hm,hf⟩,h hd hd' _ _ hr ht he _ _ hb.bounded hb.support (hf.value_unit P) ?_⟩
  rw [hf.value_mean hp]
  exact hq.failure_mean z

end Readout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
