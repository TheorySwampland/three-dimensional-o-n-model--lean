module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Increment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Path

/-! Select the least multiplicity among sources in the patch with
positive first parameter. Both strict inequalities persist under a
sufficiently small positive increment in any admissible direction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Critical Collision Pencil Filter QFTInfra.Foundation
open scoped Topology

variable {D : Set (Point 2)} {A B C : Source} {ε : ℝ} {f g : RealTest}

theorem SupportedIn.inside (ha : SupportedIn D A) (i : Fin 2) :
    Local.Inside D (A i) :=
  ⟨ha.valid i, (ha i).2.2⟩

namespace Local

theorem Inside.supported (hf : Inside D f) : SupportedIn D (bump f) := by
  intro i
  fin_cases i
  · exact ⟨hf.1.2, hf.1.1, hf.2⟩
  · exact SupportedIn.zero D 1

theorem Inside.zero (D : Set (Point 2)) : Inside D 0 :=
  (SupportedIn.zero D).inside 0

theorem Inside.add (hf : Inside D f) (hg : Inside D g) : Inside D (f + g) :=
  (hf.supported.add hg.supported).inside 0

theorem Inside.smul (hf : Inside D f) {t : ℝ} (ht : 0 ≤ t) : Inside D (t • f) :=
  (hf.supported.smul ht).inside 0

theorem patch_add (hb : B ∈ patch D A ε) (hc : SupportedIn D C) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), B + t • C ∈ patch D A ε := by
  obtain ⟨E,hE,he,rfl⟩ := hb
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl := (ht.mul_const (size C)).const_add (size E)
  rw [zero_mul, add_zero] at hl
  filter_upwards [self_mem_nhdsWithin, hl.eventually_lt_const he] with t hp hs
  have hp' : 0 ≤ t := le_of_lt hp
  refine ⟨E + t • C, hE.add (hc.smul hp'), ?_, add_assoc _ _ _⟩
  apply (size_add_le E (t • C)).trans_lt
  rwa [size_smul hp']

theorem patch_vary (hb : B ∈ patch D A ε) (hf : Inside D f) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), vary B f t ∈ patch D A ε :=
  patch_add hb hf.supported

theorem minimum {μ : FieldLaw 2} (hm : RegularLaw μ) (ha : SupportedIn D A)
    (h : ∃ B ∈ patch D A ε, 0 < first μ B) :
    ∃ B ∈ patch D A ε, 0 < first μ B ∧ Minimum μ D B := by
  classical
  have hex : ∃ n : ℕ, ∃ B ∈ patch D A ε, 0 < first μ B ∧ multiplicity μ B = n := by
    obtain ⟨B,hB,hp⟩ := h
    exact ⟨_, B, hB, hp, rfl⟩
  obtain ⟨B,hB,hp,he⟩ := Nat.find_spec hex
  refine ⟨B, hB, hp, fun f hf => ?_⟩
  have ht := first_vary_tendsto hm (supported_of_patch ha hB).valid hf.1
  filter_upwards [patch_vary hB hf, ht.eventually_const_lt hp] with t hb ht'
  exact he.trans_le (Nat.find_min' hex ⟨vary B f t, hb, ht', rfl⟩)

end Local
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
