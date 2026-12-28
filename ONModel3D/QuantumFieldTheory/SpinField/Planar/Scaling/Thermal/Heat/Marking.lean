module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Bond

/-! An outer magnetic word and one separated heat reading on a fixed
realization. Both the one-sided budget and the two-copy test will use
this word, at this point, with the actual critical bond unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Filter MeasureTheory Set StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open QFTInfra.Foundation
open Critical (reciprocal)
open scoped Topology

/-- The external multiplier `A` normalizes the original reading to one
in the limit. It stays fixed under changes of dose. The region `U` can
be the complement of the finite set of external positions. -/
structure Marking (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℝ) (ℓ : ℕ → ℕ) where
  length : ∀ n, 0 < ℓ n
  A : ℕ → ℝ
  word : ℕ → Charge Site
  C : ℝ → ℝ
  radial : ℝ → ℝ
  y : ℝ
  a : ℝ
  U : Set (Point 2)
  z : Point 2
  kernel : ℝ → Point 2 → ℝ
  dose : 0 < t
  exponent : 0 < y
  weight : 0 ≤ a
  realization : DoseLimit betaChi t (Unit.T ν ∘ ℓ) A word C
  normalized : C 0 = 1
  dilation : ∀ x ∈ Icc (0 : ℝ) 1, (1+x)^a * radial x = C (increment t y x)
  domain : IsOpen U
  full : ∀ᵐ w ∂volume, w ∈ U
  inside : z ∈ U
  continuous : ContinuousOn (Function.uncurry kernel) (Ici 0 ×ˢ U)
  bond : ∀ u : ℝ, 0 ≤ u → ∀ v ∈ U, ∀ i : Fin 3,
    Tendsto (fun n => A n * (ProbabilityTheory.covariance (cosine (word n))
      (bondValue 2 (Collision.cell (reciprocal (ℓ n) (length n)) v, i))
      (freeState (temperature betaChi (Unit.T ν) (ℓ n) (t+u))).toMeasure /
      Unit.p ν (ℓ n))) atTop (𝓝 (kernel u v))

namespace Marking

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℝ} {ℓ : ℕ → ℕ}

def value (m : Marking ν t ℓ) : ℝ := m.kernel 0 m.z

def bondCharge (m : Marking ν t ℓ) (i : Fin 3) (n : ℕ) : Charge Site :=
  let x := Collision.cell (reciprocal (ℓ n) (m.length n)) m.z
  evaluation x / evaluation (target (x,i))

/-- The thermal mark on the row is divided by the actual row expectation
of the outer word. Its limit agrees with the budget normalization. -/
theorem ratio (m : Marking ν t ℓ) (i : Fin 3) :
    Tendsto (fun n => let v := readCharge (freeState (temperature betaChi (Unit.T ν) (ℓ n) t))
      (Unit.p ν (ℓ n))⁻¹ * (mark v (m.word n) (m.bondCharge i n) / v (m.word n)))
        atTop (𝓝 m.value) := by
  have ht := m.realization.limit 0 le_rfl
  have hb := m.bond 0 le_rfl m.z m.inside i
  simp only [add_zero, m.normalized] at ht hb
  have hg := hb.div ht one_ne_zero
  rw [div_one] at hg
  refine hg.congr' ?_
  filter_upwards [ht.eventually_ne one_ne_zero] with n hn
  have ha := left_ne_zero_of_mul hn
  dsimp only [bondCharge, Pi.div_apply]
  rw [mark_eq_covariance, cosine_bond (Collision.cell (reciprocal (ℓ n) (m.length n)) m.z, i),
    mul_div_mul_left _ _ ha]
  rw [show temperature betaChi (Unit.T ν ∘ ℓ) n t =
    temperature betaChi (Unit.T ν) (ℓ n) t by rfl]
  ring

theorem positive_temperature (m : Marking ν t ℓ) :
    ∀ᶠ n in atTop, 0 ≤ temperature betaChi (Unit.T ν) (ℓ n) t := by
  filter_upwards [(m.realization.units.const_div_atTop t).eventually_lt_const
    m.realization.positive] with n hn using sub_nonneg.mpr hn.le

/-- The uniform derivative input involves only fixed orders, and no
integrals over the unbounded heat region. -/
def Uniform (Y : ℝ → Set (Marking ν t ℓ)) (M : ℝ) : Prop :=
  ∀ j : ℕ, ∃ K > (0 : ℝ), ∀ᶠ S : ℝ in atTop, ∀ m ∈ Y S,
    ∃ W, Window volume W m.z K S ∧ (3*t*m.y)⁻¹ ≤ K ∧
      Probe j (K * S ^ M) m.radial ∧
      Probe j (K * S ^ M) (localProbe volume W (m.kernel 0))

theorem Uniform.budget {Y : ℝ → Set (Marking ν t ℓ)} {M : ℝ} (h : Uniform Y M) :
    Budget (fun S => value '' Y S) M := by
  intro j
  obtain ⟨K, hK, ht⟩ := h j
  refine ⟨K, hK, ?_⟩
  filter_upwards [ht] with S hs v hv
  obtain ⟨m, hm, rfl⟩ := hv
  obtain ⟨W, hw, hk, hf, hg⟩ := hs m hm
  exact m.realization.probes_of_point m.dose m.exponent m.weight m.normalized m.dilation
    m.domain m.full m.continuous (point_of_bonds ν m.length m.bond) m.inside hw hk hf hg

end Marking

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
