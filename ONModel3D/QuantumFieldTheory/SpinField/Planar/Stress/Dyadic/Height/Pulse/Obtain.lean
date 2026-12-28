module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Fubini
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Product

/-! # The averaged local comparison from the two physical shell bounds

Averaging the squared gap avoids any joint measurability requirement
on the two information tables. The price of restoring the original
height law depends only on the number of segments and their spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Height.Minimum Height.Distance
open scoped ProbabilityTheory ENNReal


open StatisticalMechanics.PhaseDiagram
open Critical.Interaction hiding radius

namespace Band

theorem shifted_mem {n : ℕ} {S : Fin n → Finset Site}
    (h : Pairwise fun i l => Disjoint (S i) (S l))
    {a : Coefficient} (ha : baseRange a) {u : Fin n → ℝ} (hu : u ∈ cube (Fin n)) (x : Site) :
    shifted S a u x ∈ Set.Icc 0 (1 + Height.amplitude) := by
  by_cases hx : ∃ i, x ∈ S i
  · obtain ⟨i,hi⟩ := hx
    rw [shifted_at h hi]
    have hh := mem_cube.mp hu i
    exact ⟨add_nonneg (ha x).1 hh.1,by linarith [(ha x).2,hh.2]⟩
  have hn : ∀ i, x ∉ S i := not_exists.mp hx
  simp only [shifted,ite_eq_right (hn _),Finset.sum_const_zero,add_zero]
  exact ⟨(ha x).1,by linarith [(ha x).2]⟩

theorem obtains {ν : Grid.Law} (hν : IsFreeBoundaryState betaChi ν) :
    Obtains ν maxWeight margin := by
  intro I _ N W r ω b j A c L v w J n m ε p hJ hL hm he hD hfit hlarge hsmall hlo hup hs hr
  let U := cells N ω b c L v n
  let V := pairGroups N ω b c L v w n
  let g (x : Profile) := meanGap c L (kept N W ν r ω b j A x)
    (kept_measurable N W ν r ω b j A x) v J
  let G (x : Profile) := ENNReal.ofReal (g x ^ 2)
  let F (a : Coefficient) := G (profile N w a)
  let E := ENNReal.ofReal ε
  have h : Space N b L n := ⟨hD,hfit,hlarge,hsmall⟩
  have hd : Pairwise fun i l => Disjoint (V i) (V l) := pairwise h ω c v w
  have ht : Test g 2 := meanGap_test c L v J (measurable_kept N W ν r ω b j A)
  have hG : Measurable G := (ht.1.pow_const 2).ennreal_ofReal
  have hF : Measurable F := hG.comp (show Measurable (profile N w) from
    Measurable.of_eval fun i => measurable_observe _)
  have hf : jointDose V F (2 * (E + E + E)) := by
    intro a ha
    have hm' : Measurable fun q => F (shifted V a q) := hF.comp (measurable_shifted V a)
    refine append_estimate hm' (sideInfo_le hν p h hJ hL hlo hup hs w ha false)
      (sideInfo_le hν p h hJ hL hlo hup hs w ha true) ?_
    intro u hu t hτ
    let d := shifted V a (Fin.append u t)
    have hh := hr d (shifted_mem hd ha (append_mem.mpr ⟨hu,hτ⟩))
    change keptInfo N W ν r ω b j A c L v J (profile N w d) ≤ E +
      innerInfo N ν r ω b j A c L v J (profile N w d) +
      outerInfo N ν r ω b j A c L v J (profile N w d) at hh
    rw [show d = shifted (pairGroups N ω b c L v w n) a (Fin.append u t) from rfl,
      innerInfo_pair N ν r ω b j A c L v J h,outerInfo_pair N ν r ω b j A c L v J h] at hh
    exact (meanGap_square c L (kept N W ν r ω b j A (profile N w d))
      (kept_measurable N W ν r ω b j A _) v J).trans (mul_le_mul_of_nonneg_left hh bot_le)
  have hu : Measurable (fun η => Height.level N.k N.D (w,η)) :=
    Measurable.of_eval fun i => (Height.measurable_level N.k N.D i).comp measurable_prodMk_left
  have hc : incidentGroups N r ω b c L v (List.ofFn U) := incident p h
  have hR : 84 * (width L : ℝ) ≤ N.length b * N.D * (scaleRadius m N.D : ℝ) := by
    rw [he]
    exact scale_bound N b hm hD
  have hb : DoseBound (2 * (E + E + E)) ((List.ofFn U).map (selected N.k N.D w)) F := by
    rw [show U = cells N ω b c L v n from rfl,map_cells]
    exact hf.doseBound hd hF
  have hv := fixed_offset N.k N.D w (L := List.ofFn U) (R := scaleRadius m N.D)
    (fun T hT => (hc T hT).1)
    (fun T hT => p.height_radius hD hR (hc T hT).1 (hc T hT).2) hG hb
  rw [List.length_ofFn,show 2 * (E + E + E) = 6 * E by ring] at hv
  exact (second_mean (μ := Height.uniform) (ht.comp hu)).trans hv

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
