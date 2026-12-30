module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Obtain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Local.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Local.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Local.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input

/-! The averaged local comparison from the two shell bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Block

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Block

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Height.Minimum Height.Distance
open scoped ProbabilityTheory ENNReal

open StatisticalMechanics.PhaseDiagram
open Critical.Interaction hiding radius
open Scaling.Equator.Window

namespace Band
open Stress.Fixed.Construction.Mesh.Root.Block.Band

section
variable {I : Type} {N : Nets} {ν : Grid.Law} {r L n : ℕ} {ω : Nets.Sample} {b : Bool}
    {c v : Site} {j : I → Nets.Label} {A : Finset I} {J : Finset Site}
    {m : ℝ} {E : ℝ≥0∞}

variable (β) in
def sideInfo (N : Nets) (ν : Grid.Law) (r : ℕ) (ω : Nets.Sample) (b : Bool)
    (j : I → Nets.Label) (A : Finset I) (c : Site) (L : ℕ) (v : Site) (w : Point 2)
    (J : Finset Site) (a : Coefficient) (e : Bool) (u : Fin n → ℝ) : ℝ≥0∞ :=
  info β ν c L v J e (Band.table N ν r ω b j A c L v (boxSum ν (width L)) w a e u)

theorem sideInfo_le (hν : Row β ν) (p : Panel N r ω b j A c L v)
    (h : Space N b L n) (hJ : J ∈ pinsets v) (hL : 1 ≤ L)
    (hl : m ≤ unitDose N ν b (boxSum ν (width L)))
    (hu : unitDose N ν b (boxSum ν (width L)) ≤ m^3)
    (hs : Offered β ν n maxWeight (margin n) m (width L) E)
    (w : Point 2) {a : Coefficient} (ha : baseRange a) (e : Bool) :
    (∫⁻ u in cube (Fin n), sideInfo β N ν r ω b j A c L v w J a e u) ≤ E := by
  have hx := (hν.boxSum_pos (width L)).le
  have ht := motion hν p h hx w ha e
  have hw := hs (center c L v) (exterior 0) (unit e) (unit_eq e) _ hl hu
    _ _ _ _ (source_subset c L v e) (sink_disjoint c v hL e)
    (sink_subset c L v e) (pins_subset c L hJ) (pinsets_rect c L hJ)
    (support_subset p (A' := rows N ω c L v j A e) rows_subset) _ _ _ _ (layout n) ht
  simp only [sideInfo,info,law_eq]
  exact hw

end

section
variable {I : Type} {n : ℕ} (N : Nets) (ν : Grid.Law) (r : ℕ) (ω : Nets.Sample)
    (b : Bool) (j : I → Nets.Label) (A : Finset I) (c : Site) (L : ℕ) (v : Site)
    (J : Finset Site)

theorem info_eq (h : Space N b L n) (w : Point 2) (a : Coefficient)
    (e : Bool) (u t : Fin n → ℝ) :
    info β ν c L v J e (whitePanel N ν r ω b j (rows N ω c L v j A e) (boxSum ν (width L))
      (profile N w (shifted (pairGroups N ω b c L v w n) a (Fin.append u t)))) =
      sideInfo β N ν r ω b j A c L v w J a e (takeSide e u t) := by
  simp only [sideInfo,info,Band.table]
  rw [read_equal h ν r ω j A c v _ w a e u t]

theorem innerInfo_pair (h : Space N b L n) (w : Point 2) (a : Coefficient)
    (u t : Fin n → ℝ) :
    innerInfo β N ν r ω b j A c L v J
      (profile N w (shifted (pairGroups N ω b c L v w n) a (Fin.append u t))) =
      sideInfo β N ν r ω b j A c L v w J a false u := by
  rw [innerInfo_eq]
  exact info_eq N ν r ω b j A c L v J h w a false u t

theorem outerInfo_pair (h : Space N b L n) (w : Point 2) (a : Coefficient)
    (u t : Fin n → ℝ) :
    outerInfo β N ν r ω b j A c L v J
      (profile N w (shifted (pairGroups N ω b c L v w n) a (Fin.append u t))) =
      sideInfo β N ν r ω b j A c L v w J a true t := by
  rw [outerInfo_eq]
  exact info_eq N ν r ω b j A c L v J h w a true u t

end

end Band

end

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Height.Minimum Height.Distance
open scoped ProbabilityTheory ENNReal

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
    {S : Ω → I × Fin 2 → Observable} (c : Site) (L : ℕ) (v : Site) (J : Finset Site)

private theorem measure_family
    (hS : ∀ u, Measurable fun p : Ω × SpinConfiguration 2 => S p.1 u p.2)
    (κ : Kernel (Source I) (SpinConfiguration 2)) [IsMarkovKernel κ]
    {P : Source I → Grid.Law} (hκ : ∀ p, κ p = (P p).toMeasure) :
    Measurable fun p : Ω × Source I =>
      image (P p.2) (S p.1) (output (S p.1) p.2) (LayerBridge.Exterior.read (tile c L v)) := by
  have hy : Measurable fun p : Ω × Source I => output (S p.1) p.2 :=
    Measurable.of_eval fun i => ((hS i).comp (measurable_fst.prodMk measurable_snd.fst)).add
      ((measurable_pi_apply i).comp measurable_snd.snd)
  exact Height.Distance.image_measurable (S := fun p => S p.1)
    (P := fun p : Ω × Source I => P p.2) (κ.comap Prod.snd measurable_snd)
    (fun p => hκ p.2)
    (fun i => (hS i).comp (measurable_fst.fst.prodMk measurable_snd)) hy
    (F := fun _ => LayerBridge.Exterior.read (tile c L v)) ((LayerBridge.Exterior.continuous_read _).measurable.comp measurable_snd)

theorem meanGap_test (hS : ∀ u, Measurable fun p : Ω × SpinConfiguration 2 => S p.1 u p.2) :
    Gap.Report.Test (fun x => meanGap β c L (S x) (slice_signal hS x) v J) 2 := by
  let U := ball c L v 3 \ Block.region c L J
  let Y := Pattern 2 (tile c L v)
  let K (p : Ω × Source I) := ringLaw β c L (S p.1) (slice_signal hS p.1) v J p.2
  let H (p : Ω × Source I) := freeLaw β c L (S p.1) (slice_signal hS p.1) v J p.2
  have hk : Measurable K := measure_family c L v hS
    (P := fun p => updateLaw β U p.1)
    ((specification 2 β U).comap Prod.fst measurable_fst) (fun _ => rfl)
  have hh : Measurable H := measure_family c L v hS
    (P := fun p => referencePrior β c L v J p.1)
    ((baseline β c L v J).comap (fun p => LayerBridge.Exterior.read (Block.region c L J) p.1)
      ((LayerBridge.Exterior.continuous_read _).measurable.comp measurable_fst)) (fun _ => rfl)
  let κ : Kernel (Ω × Source I) Y := ⟨K,hk⟩
  let η : Kernel (Ω × Source I) Y := ⟨H,hh⟩
  have : IsMarkovKernel κ := ⟨fun p =>
    image_probability (updateLaw β U p.2.1) (slice_signal hS p.1)
      (output (S p.1) p.2) (LayerBridge.Exterior.continuous_read _).measurable⟩
  have : IsMarkovKernel η := ⟨fun p =>
    image_probability (referencePrior β c L v J p.2.1) (slice_signal hS p.1)
      (output (S p.1) p.2) (LayerBridge.Exterior.continuous_read _).measurable⟩
  have ht := Gap.Report.variation_test κ η
  let μ := dataLaw β c L v I
  have : SFinite μ := @instSFiniteOfSigmaFinite _ _ _ inferInstance
  exact ⟨(ht.1.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable,
    fun x => (ht.comp (measurable_prodMk_left (x := x))).mean μ⟩

end

section

variable {β : ℝ}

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
open Stress.Fixed.Construction.Mesh.Root.Block.Band

theorem obtains {ν : Grid.Law} (hν : Row β ν) :
    Obtains β ν maxWeight margin := by
  intro I _ N W r ω b j A c L v w J n m ε p hJ hL hm he hD hfit hlarge hsmall hlo hup hs hr
  let U := cells N ω b c L v n
  let V := pairGroups N ω b c L v w n
  let g (x : Profile) := meanGap β c L (kept N W ν r ω b j A x)
    (kept_measurable N W ν r ω b j A x) v J
  let G (x : Profile) := ENNReal.ofReal (g x ^ 2)
  let F (a : Coefficient) := G (profile N w a)
  let E := ENNReal.ofReal ε
  have h : Space N b L n := ⟨hD,hfit,hlarge,hsmall⟩
  have hd : Pairwise fun i l => Disjoint (V i) (V l) := pairwise h ω c v w
  have ht : Gap.Report.Test g 2 := meanGap_test c L v J (measurable_kept N W ν r ω b j A)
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
    change keptInfo β N W ν r ω b j A c L v J (profile N w d) ≤ E +
      innerInfo β N ν r ω b j A c L v J (profile N w d) +
      outerInfo β N ν r ω b j A c L v J (profile N w d) at hh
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

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Block
end
