module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.External
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice

/-! Fixed-dose identification over a single critical cluster. There
is no hypothesis of convergence for a varying dose or of uniqueness
of the critical field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Critical Collision Filter NonGaussian
open scoped Topology

/-- Two extractions using one and the same critical law and one
positive dose have the same heated law. -/
def Consistent (ν : State) (S : LatticeFamily) (p : RealTest) (Q : FieldLaw 2) : Prop :=
  ∀ t > (0:ℝ), ∀ u v : ℕ → ℕ, ∀ P V : FieldLaw 2,
    HeatedLimit ν S p (Unit.T ν) t u Q P →
    HeatedLimit ν S p (Unit.T ν) t v Q V → P = V

variable {ν : State} {S : LatticeFamily} {p : RealTest} {u v : ℕ → ℕ}
    {t : ℝ} {P Q : FieldLaw 2}

/-- Along every mesh sequence realizing the prescribed critical
law the same heated limit is attained, including all moments. -/
theorem Consistent.field (hf : Consistent ν S p Q)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hT : Tendsto (Unit.T ν) atTop atTop) (ht : 0 < t)
    (h : HeatedLimit ν S p (Unit.T ν) t u Q P)
    (hv : Tendsto v atTop atTop) (hvp : ∀ i, 0 < v i)
    (hc : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S p) (reciprocal (v i) (hvp i))) Q) :
    HasFieldLimit atTop (fun i => law (Reheat.row (Unit.T ν) t (v i)) S
      (probeUnit ν S p) (reciprocal (v i) (hvp i))) P := by
  let F (i : ℕ) := law (Reheat.row (Unit.T ν) t (v i)) S
    (probeUnit ν S p) (reciprocal (v i) (hvp i))
  have he (a : ℕ → ℕ) (ha : Tendsto a atTop atTop) :
      ∃ k : ℕ → ℕ, HasFieldLimit atTop (fun i => F (a (k i))) P := by
    obtain ⟨b,hb,hvb⟩ := strictMono_subseq_of_tendsto_atTop (hv.comp ha)
    have hab := ha.comp hb.tendsto_atTop
    have hc' : HasFieldLimit atTop (fun i => law ν S (probeUnit ν S p)
        (reciprocal (v (a (b i))) (hvp (a (b i))))) Q :=
      ⟨hc.1.comp hab,fun n f => ⟨(hc.2 n f).1,fun _ => (hc.2 n f).2.1 _,
        (hc.2 n f).2.2.comp hab⟩⟩
    obtain ⟨k,V,_,hV⟩ := joint_subseq hν hS hp hT ht hvb
      (fun i => hvp (a (b i))) hc'
    have hVP := hf t ht _ _ V P hV h
    subst V
    exact ⟨b ∘ k,hV.heated⟩
  refine ⟨tendsto_of_subseq_tendsto ?_,fun n f => ⟨(h.heated.2 n f).1,
    fun i => integrable_law _ hS _ _ n f,tendsto_of_subseq_tendsto ?_⟩⟩
  · intro a ha
    obtain ⟨k,hk⟩ := he a ha
    exact ⟨k,hk.1⟩
  · intro a ha
    obtain ⟨k,hk⟩ := he a ha
    exact ⟨k,(hk.2 n f).2.2⟩

theorem Consistent.family (hf : Consistent ν S p Q)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hT : Tendsto (Unit.T ν) atTop atTop) (ht : 0 < t)
    (h : HeatedLimit ν S p (Unit.T ν) t u Q P) :
    ∃ U : ℝ → FieldLaw 2, U 0 = P ∧
      ∀ w ≥ (0:ℝ), HeatedLimit ν S p (Unit.T ν) (t+w) u Q (U w) := by
  have hw (w : ℝ) : ∃ V, 0 ≤ w → HeatedLimit ν S p (Unit.T ν) (t+w) u Q V := by
    by_cases hw : 0 ≤ w
    · have ht' := add_pos_of_pos_of_nonneg ht hw
      obtain ⟨_,V,_,hV⟩ := joint_subseq hν hS hp hT ht' h.strict h.pos h.critical
      exact ⟨V,fun _ => ⟨h.strict,h.pos,h.critical,
        hf.field hν hS hp hT ht' hV h.strict.tendsto_atTop h.pos h.critical⟩⟩
    exact ⟨P,fun hn => (hw hn).elim⟩
  choose U hU using hw
  exact ⟨U,hf t ht u u (U 0) P (by simpa only [add_zero] using hU 0 le_rfl) h,hU⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
