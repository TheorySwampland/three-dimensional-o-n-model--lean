module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Diamond.Safe

/-! # A common open neighborhood of a vertical segment for compact transverse momenta -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Diamond

open Set Complex Filter
open scoped Topology

variable {b : ℝ} {P : Set ℝ}

/-- The two representatives of the diagonal momenta lie in the same strip. -/
def east (q : ℂ) (p : ℝ) := q + p

def west (q : ℂ) (p : ℝ) := q - p + ((2 * Real.pi : ℝ) : ℂ)

def joint : Set (ℝ × ℂ × ℝ) :=
  {u | Safe u.1 (east u.2.1 u.2.2) ∧ Safe u.1 (west u.2.1 u.2.2)}

theorem joint_open : IsOpen joint := by
  have hl : Continuous (fun u : ℝ × ℂ × ℝ => (u.1,east u.2.1 u.2.2)) := by
    unfold east
    fun_prop
  have hr : Continuous (fun u : ℝ × ℂ × ℝ => (u.1,west u.2.1 u.2.2)) := by
    unfold west
    fun_prop
  exact (safe_open.preimage hl).inter (safe_open.preimage hr)

theorem vertical {t p : ℝ} (ht : t ∈ Icc 0 b) (hp : p ∈ Ioo 0 (2*Real.pi))
    (hc : Real.cosh b + Real.cos p < 2) : (0,t * I,p) ∈ joint := by
  have hh : Real.cosh t + Real.cos p < 2 := by
    refine lt_of_le_of_lt (add_le_add_left (Real.cosh_le_cosh.mpr ?_) _) hc
    rw [abs_of_nonneg ht.1, abs_of_nonneg (ht.1.trans ht.2)]
    exact ht.2
  have hm : 0 < 2*Real.pi-p ∧ 2*Real.pi-p < 2*Real.pi :=
    ⟨sub_pos.mpr hp.2, sub_lt_self _ hp.1⟩
  change Safe 0 (east (t*I) p) ∧ Safe 0 (west (t*I) p)
  refine ⟨safe_zero ?_ ?_,safe_zero ?_ ?_⟩
  · simpa [east, slit] using hp
  · simpa [east] using hh
  · simpa [west, slit,sub_eq_add_neg,add_comm] using hm
  · simpa [west,show -p + 2*Real.pi = 2*Real.pi-p by ring,Real.cos_two_pi_sub] using hh

theorem tube (hP : IsCompact P) (hπ : P ⊆ Ioo 0 (2*Real.pi))
    (hs : ∀ p ∈ P, Real.cosh b + Real.cos p < 2) :
    ∃ (ε : ℝ) (U : Set ℂ), 0 < ε ∧ ε < 1 ∧ IsOpen U ∧
      (∀ t ∈ Icc 0 b, (t:ℂ)*I ∈ U) ∧
      ∀ q ∈ U, ∀ p ∈ P, Safe ε (east q p) ∧ Safe ε (west q p) := by
  let Q := (fun t : ℝ => (t:ℂ)*I) '' Icc 0 b
  have hQ : IsCompact Q := isCompact_Icc.image (by fun_prop)
  have hin : {0} ×ˢ (Q ×ˢ P) ⊆ joint := by
    rintro ⟨e,q,p⟩ ⟨he,hq,hp⟩
    change e = 0 at he
    obtain ⟨t,ht,ht'⟩ := hq
    change (t:ℂ)*I = q at ht'
    subst e q
    exact vertical ht (hπ hp) (hs p hp)
  obtain ⟨W,V,hW,hV,hw,hv,h₁⟩ := generalized_tube_lemma isCompact_singleton
    (hQ.prod hP) joint_open hin
  obtain ⟨U,R,hU,_,hu,hr,h₂⟩ := generalized_tube_lemma hQ hP hV hv
  have ha : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ W :=
    mem_nhdsWithin_of_mem_nhds (hW.mem_nhds (hw (mem_singleton _)))
  have hb : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have hc : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,he,he',he''⟩ := (ha.and (hb.and hc)).exists
  exact ⟨ε,U,he'',he',hU,fun t ht => hu ⟨t,ht,rfl⟩, fun q hq p hp =>
    h₁ (show (ε,q,p) ∈ W ×ˢ V from ⟨he,h₂ ⟨hq,hr hp⟩⟩)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Diamond
end
