module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Endpoint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Amplify
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! From an orbit of the heated law to the moving singlet line. The
energy function on the cluster set, and not a choice of energies on
the approximating rows, enters the physical inputs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

open Critical Critical.Interaction Filter Infrared

namespace Infrared

variable {P Q : FieldLaw 2} {G d : ℝ → ℝ} {S : ℕ → ℝ} {Δ e : ℝ}

/-- Identify the dimension in an arbitrary convergent row. Extracting
another subsequence does not change the field or its two-point ratio. -/
theorem Limit.scales (h : Limit P G d S Q Δ e) (hx : Extracts P G) : Scales Q Δ := by
  have := OrderedPhase.fieldLaw_t2Space 2
  obtain ⟨φ, Y, δ, hφ, hl, hs, hr⟩ := hx S h.large
  have hq : Y = Q := tendsto_nhds_unique hl.1 (h.field.1.comp hφ.tendsto_atTop)
  have ht := tendsto_nhds_unique (hr 2 two_pos) ((h.ratio 2 two_pos).comp hφ.tendsto_atTop)
  have heq : δ = Δ := by
    have h' := (Real.rpow_right_inj two_pos one_lt_two.ne').mp ht
    linarith
  exact hq ▸ heq ▸ hs

end Infrared

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
  {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}
  {G : ℝ → ℝ} {H A : Dipole} {α η C : ℝ}

/-- Choose the moving weight on one heated orbit. The radial and
recovery estimates may be proved for any representation of the
indicated endpoint energies. The lattice walls and both magnetic
probes are fixed before that choice. -/
theorem HeatedLimit.line_of_orbit (h : HeatedLimit ν S p T q u Q P)
    (hS : IsRawField S) (hT : Tendsto T atTop atTop) (hq : 0 < q)
    (hH : H.Admissible) (hi : H.Inside) (hA : A.Admissible) (ha : A.Distant)
    (ho : Reheat.Orbit P G η) (hs : ∀ Y ∈ Infrared.cluster P G, ∃ Δ : ℝ, Scales Y Δ)
    (hα : 0 < α) {E : FieldLaw 2 → ℝ}
    (hc : ContinuousOn E (Infrared.cluster P G)) (he : ∀ Y ∈ Infrared.cluster P G, E Y ≤ 11/4)
    (hC : 0 < C) (hcut : ∀ s : ℝ, 1 ≤ s → ∀ᶠ i in atTop,
      Pinning (h.lattice hS i).β ((h.lattice hS i).radius s) C)
    (hb : ∀ d : ℝ → ℝ, (∀ (s : ℕ → ℝ) (Y : FieldLaw 2) (Δ e : ℝ),
      Limit P G d s Y Δ e → Scales Y Δ ∧ e = E Y) →
      Coupled P G d H A α ∧ Transfer P G d (wallCost (h.lattice hS) G H) α ∧
        Recovery (h.lattice hS) P G d H A α) :
    ∃ d : ℝ → ℝ, Line α d (wallCost (h.lattice hS) G H) (covariance P G H A) := by
  have hG := ho.strict.positive
  have hx := ho.extracts hs
  obtain ⟨d, hd, hcompact, henergy⟩ := hx.choose hG hc he
  obtain ⟨hr, ht, hp⟩ := hb d fun s Y Δ e hl => ⟨hl.scales hx, henergy s Y Δ e hl⟩
  obtain ⟨D, hD, hm⟩ := h.initial hS hT hq hH hi ho
  have hl : HasFieldLimit atTop (fun i => (h.lattice hS i).field) P := h.heated
  have hβ : ∀ᶠ i in atTop, 0 ≤ (h.lattice hS i).β :=
    (h.strict.tendsto_atTop.eventually
      (eventually_temperature_mem NonGaussian.Threshold.betaChi_pos hT hq)).mono
        fun _ h' => h'.1.le
  obtain ⟨K, hk⟩ := separated_of_pinning ho hl hβ hA ha hC hcut
  have hm' : Initial (h.lattice hS) G H (max D K) :=
    fun r hr s hs => (hm r hr s hs).mono fun _ h' => h'.trans (le_max_left ..)
  have hsep (s : ℝ) (hs : 1 ≤ s) :
      ∀ᶠ i in atTop, (h.lattice hS i).Separated G A s (max D K) :=
    (hk s hs).mono fun _ hi => hi.mono (le_max_right ..)
  have hD' := hD.trans (le_max_left D K)
  exact ⟨d, h.line hS hT hq hH hA hG hα (fun s _ => hd s) hcompact
    (hp.projection hα hm hl ht) ht hr hD' hm'.wall_bound
    fun _ hr _ hs => hm'.compare hl hi ha.outside hD' h.strict.tendsto_atTop hsep hr hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
