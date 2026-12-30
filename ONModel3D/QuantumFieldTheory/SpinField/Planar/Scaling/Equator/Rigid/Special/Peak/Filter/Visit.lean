module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Continuity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Test
import Mathlib.Tactic.Linarith

/-! Pass from one realizing ultrafilter to a neighborhood of the law.
The exponent and the wall multiplier may be chosen after the ultrafilter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter

open Critical Critical.Interaction Filter NonGaussian Set
open Stress.Fixed Stress.Fixed.Construction.Mesh
open Selection.Speed (spacing)
open scoped Topology

variable {ν : Grid.Law} {S : LatticeFamily} {p : RealTest} {P : FieldLaw 2}
    {s B b δ C δ' C' : ℝ}

theorem Scaled.relax (h : Scaled ν s B δ C) (hB : 1 ≤ B)
    (hδ : δ' ≤ δ) (hC : C ≤ C') : Scaled ν s B δ' C' := by
  have hpow (d : ℝ) : B^(-d-4*δ) ≤ B^(-d-4*δ') :=
    Real.rpow_le_rpow_of_exponent_le hB (by linarith only [hδ])
  refine ⟨?_,?_,?_⟩
  · intro V hV hp e he hc
    obtain ⟨Z,hZ,hσ,h₁,h₂⟩ := h.remove V hV hp e he hc
    exact ⟨Z,hZ,hσ,h₁.trans (mul_le_mul_of_nonneg_right hC (m_nonneg ..)),
      h₂.trans (add_le_add (mul_le_mul_of_nonneg_right (hpow 4) (m_nonneg ..))
        (mul_le_mul_of_nonneg_right hC he))⟩
  · intro X hX
    exact (h.scalar X hX).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hC (m_nonneg ..)))
  intro V hV hp
  exact (h.polar V hV hp).trans (mul_le_mul_of_nonneg_right (hpow 2) (m_nonneg ..))

/-- A multiplier somewhere in a fixed interval works at this width. -/
def Allows (ν : Grid.Law) (b D δ C s : ℝ) : Prop :=
  ∃ B ∈ Icc b D, Scaled ν s B δ C

theorem Allows.relax {D D' : ℝ} (h : Allows ν b D δ C s)
    (hb : 1 ≤ b) (hD : D ≤ D') (hδ : δ' ≤ δ) (hC : C ≤ C') :
    Allows ν b D' δ' C' s := by
  obtain ⟨B,⟨hl,hu⟩,h⟩ := h
  exact ⟨B,⟨hl,hu.trans hD⟩,h.relax (hb.trans hl) hδ hC⟩

def VisitLaw (ν : Grid.Law) (S : LatticeFamily) (p : RealTest) (P : FieldLaw 2) (b : ℝ) : Prop :=
  ∀ s : ℕ → ℝ, Tendsto s atTop atTop →
    Tendsto (fun i => law ν S (probeUnit ν S p) (spacing (Real.log (s i)))) atTop (𝓝 P) →
    ∃ u : Ultrafilter ℕ, (u : Filter ℕ) ≤ atTop ∧
      ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∃ B ≥ b, ∀ᶠ i in u, Scaled ν (s i) B δ C

private def near (ν : Grid.Law) (S : LatticeFamily) (p : RealTest) (P : FieldLaw 2) : Filter ℝ :=
  atTop ⊓ comap (spacing ∘ Real.log) (atBot ⊓ comap (law ν S (probeUnit ν S p)) (𝓝 P))

private theorem near_estimate (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hb : 1 ≤ b) (h : VisitLaw ν S p P b) :
    ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∃ D ≥ b, ∀ᶠ s in near ν S p P, Allows ν b D δ C s := by
  have : (atBot ⊓ comap (law ν S (probeUnit ν S p)) (𝓝 P)).IsCountablyGenerated :=
    Orbit.visit_countablyGenerated hν hS hp P
  have : (near ν S p P).IsCountablyGenerated := by unfold near; infer_instance
  by_contra hf
  obtain ⟨V,hV⟩ := (near ν S p P).exists_antitone_basis
  let c (i : ℕ) := (i:ℝ)+1
  have hbad (n : ℕ) : ∃ s ∈ V n, ¬ Allows ν b (max b (c n)) (c n)⁻¹ (c n) s := by
    have hn : ¬∀ᶠ s in near ν S p P, Allows ν b (max b (c n)) (c n)⁻¹ (c n) s :=
      fun he => hf ⟨(c n)⁻¹,by dsimp [c]; positivity,c n,by dsimp [c]; positivity,
        max b (c n),le_max_left ..,he⟩
    obtain ⟨s,hs,hs'⟩ := ((not_eventually.mp hn).and_eventually (hV.mem n)).exists
    exact ⟨s,hs',hs⟩
  choose s hs hfail using hbad
  have htt : Tendsto s atTop (near ν S p P) := hV.tendsto hs
  have hl := (tendsto_comap_iff.mp (htt.mono_right inf_le_right)).mono_right inf_le_right
  have hlim := tendsto_comap_iff.mp hl
  obtain ⟨u,hu,δ,hδ,C,_,B,hB,he⟩ := h s (htt.mono_right inf_le_left) hlim
  have hc : Tendsto c u atTop :=
    (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop (R := ℝ))).mono_left hu
  obtain ⟨i,hi,hc',hd,hb'⟩ := (he.and ((hc.eventually_ge_atTop C).and
    ((hc.inv_tendsto_atTop.eventually_le_const hδ).and (hc.eventually_ge_atTop B)))).exists
  exact hfail i ⟨B,⟨hB,hb'.trans (le_max_right ..)⟩,hi.relax (hb.trans hB) hd hc'⟩

theorem VisitLaw.neighborhood (h : VisitLaw ν S p P b) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hb : 1 ≤ b) :
    ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∃ D ≥ b, ∃ O : Set (FieldLaw 2), IsOpen O ∧ P ∈ O ∧
      ∀ᶠ s : ℝ in atTop, law ν S (probeUnit ν S p) (spacing (Real.log s)) ∈ O →
        Allows ν b D δ C s := by
  obtain ⟨δ,hδ,C,hC,D,hD,he⟩ := near_estimate hν hS hp hb h
  have hl : atTop ⊓ comap (fun s => law ν S (probeUnit ν S p) (spacing (Real.log s)))
      (𝓝 P) ≤ near ν S p P := by
    unfold near
    rw [comap_inf,comap_comap]
    exact le_inf inf_le_left (le_inf (inf_le_left.trans
      (Selection.Observation.tendsto_spacing.comp Real.tendsto_log_atTop).le_comap) inf_le_right)
  obtain ⟨A,hA,E,hE,hAE⟩ := mem_inf_iff_superset.mp (hl he)
  obtain ⟨V,hV,hVE⟩ := mem_comap.mp hE
  obtain ⟨O,hO,ho,hP⟩ := mem_nhds_iff.mp hV
  refine ⟨δ,hδ,C,hC,D,hD,O,ho,hP,?_⟩
  filter_upwards [hA] with s hs hm
  exact hAE ⟨hs,hVE (hO hm)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter
end
