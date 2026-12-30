module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Table.Pole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Relative
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Dyadic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Scaled
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integrating the finite table on the patch. The exceptional radii
can depend on the latitude, since the measured table and the relative
terms are jointly integrable before applying annular duality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Table

open Filter MeasureTheory Real Set
open Loop (patch latitude Weight)
open UniqueCFT.Geometry (angleWidth angleWidth_pos)
open scoped Topology

variable {a b c h θ r κ : ℝ} {n k l : ℕ}

open Metric
open Corner.Shape (radius radius_pos radius_strict)
open Latitude (widths belt)
open Physical (core hull thickness)
open UniqueCFT.Entropy.Sweep (magnify)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {ξ : ℝ → H} {T : ℝ} {z : ℝ × ℝ}

open Corner (Rotations Polar rotateSphere)
open Corner.Shape (reading_fixed)
open Latitude (tubeCost)
open Physical (arc)
open UniqueCFT.Entropy.Sweep.ArcLoop (overlap_union rotated)
local notation "R" => Corner.Mix.reading

open Latitude (Short caps caps_integrable relativeTable secant)
open UniqueCFT.Entropy.Sweep (PlanarMap)
open Loop.Time

variable {η : ℝ × ℝ → ℝ} {τ : ℕ → ℝ} {V : Filter Light.Index}

private theorem extend_positive {f g : ℝ × ℝ → ℝ}
    (h : ∀ ψ, Weight ψ → 0 ≤ ψ → tsupport ψ ⊆ patch → Integrable fun z => ψ z * f z)
    (hg : ContDiff ℝ 1 g) (hs : tsupport g ⊆ patch) (h₀ : 0 ≤ g)
    (hc : HasCompactSupport g) (ht : 0 < ∫ z, g z) :
    Integrable fun z => g z * f z := by
  let a := ∫ z, g z
  let ψ (z : ℝ × ℝ) := a⁻¹ * g z
  have ha : 0 < a := ht
  have hψ : tsupport ψ ⊆ tsupport g := tsupport_mul_subset_right
  have hw : Weight ψ := by
    refine ⟨contDiff_const.mul hg,hc.mul_left,?_⟩
    unfold ψ
    rw [integral_const_mul]
    exact inv_mul_cancel₀ ha.ne'
  have hi := h ψ hw (fun z => mul_nonneg (inv_nonneg.mpr ha.le) (h₀ z)) (hψ.trans hs)
  refine (hi.const_mul a).congr (.of_forall fun z => ?_)
  dsimp only [ψ]
  rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]

theorem extend_signed {f : ℝ × ℝ → ℝ}
    (h : ∀ ψ, Weight ψ → 0 ≤ ψ → tsupport ψ ⊆ patch → Integrable fun z => ψ z * f z)
    (hw : Weight η) (hs : tsupport η ⊆ patch) :
    Integrable fun z => η z * f z := by
  have ho : IsOpen patch := isOpen_Ioo.prod isOpen_Ioo
  obtain ⟨U,hu,hb,hd,hc⟩ := exists_open_between_and_isCompact_closure hw.compact ho hs
  obtain ⟨p,hp,hn,hu',he⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    hu (isClosed_tsupport η) hb
  obtain ⟨K,hK,hK'⟩ := Latitude.test_bound hw
  let g (z : ℝ × ℝ) := K*p z
  have hg : ContDiff ℝ 1 g := contDiff_const.mul hp
  have hv : tsupport g ⊆ closure U := by
    refine tsupport_mul_subset_right.trans ?_
    rw [tsupport,hu']
  have hm : HasCompactSupport g := hc.of_isClosed_subset (isClosed_tsupport g) hv
  have h₀ : 0 ≤ g := fun z => mul_nonneg hK.le (hn (mem_range_self z)).1
  have hl (z : ℝ × ℝ) : |η z| ≤ g z := by
    by_cases hz : z ∈ tsupport η
    · simpa only [g,(he z).mp hz,mul_one] using hK' z
    rw [image_eq_zero_of_notMem_tsupport hz,abs_zero]
    exact h₀ z
  have hη := hw.smooth.continuous.integrable_of_hasCompactSupport hw.compact (μ := volume)
  have hi := hg.continuous.integrable_of_hasCompactSupport hm (μ := volume)
  have ht : 0 < ∫ z, g z := by
    have hb := integral_mono hη hi fun z => (le_abs_self _).trans (hl z)
    rw [hw.mass] at hb
    exact zero_lt_one.trans_le hb
  have h₁ := extend_positive h hg (hv.trans hd) h₀ hm ht
  have h₂ := extend_positive h (hw.smooth.add hg)
    ((tsupport_add _ _).trans (union_subset hs (hv.trans hd)))
    (fun z => by change 0 ≤ η z + g z; linarith only [(abs_le.mp (hl z)).1])
    (hw.compact.add hm) (by
      rw [integral_add hη hi,hw.mass]
      exact add_pos one_pos ht)
  exact (h₂.sub h₁).congr (.of_forall fun z => by simp only [Pi.sub_apply]; ring)

variable [TopologicalSpace.SeparableSpace H]

theorem change_integral (p : Polar G (ξ T)) (hg : Rotations G ξ) (w : Seamless (planeNet G.net))
    (hw : Weight η) (hs : tsupport η ⊆ patch)
    (h₁ : Short 1 (Loop.arc n)) (h₂ : Short 1 (2*Loop.arc n)) :
    Integrable (fun z => η z * change G (ξ T) z n) ∧
      (∫ z, η z * change G (ξ T) z n) = relativeTable G (ξ T) η n := by
  let F (h : ℝ) (z : ℝ × ℝ) := η z * tubeCost G (ξ T) z.1 z.2 h
  let h := Loop.arc n
  have ha : Integrable (F h) := h₁.weighted p hg w hw hs
  have hb : Integrable (F (2*h)) := h₂.weighted p hg w hw hs
  have hc := caps_integrable p hw hs
  have he : (fun z => η z * change G (ξ T) z n) = fun z =>
      caps G (ξ T) η z + (-(2*π)/h) * (F (2*h) z-F h z) := by
    funext z
    dsimp only [caps,change,ends,arcCost,F,h]
    ring
  rw [he]
  have hi : Integrable fun z => (-(2*π)/h) * (F (2*h) z-F h z) :=
    (hb.sub ha).const_mul (-(2*π)/h)
  refine ⟨hc.add hi,?_⟩
  rw [integral_add hc hi,integral_const_mul,integral_sub hb ha]
  rfl

def average (G : Ground H) (x : H) (η : ℝ × ℝ → ℝ) (n : ℕ) :=
  ∫ θ, ∫ r, η (θ,r) * table G x (θ,r) n

theorem integral_table (q : Lower.Source G τ V) (p : Polar G (ξ T)) (hg : Rotations G ξ)
    (hd : ∀ s : ℝ, 0 < s →
      PlanarMap G.vacuum (planeNet G.net) (planeNet G.net) (fun u => s • u))
    (hw : Weight η) (hs : tsupport η ⊆ patch) (hn : 0 < n)
    (h₁ : Short 1 (Loop.arc n)) (h₂ : Short 1 (2*Loop.arc n))
    (hr : Readable (ξ T) (planeNet G.net) η n)
    (hv : Integrable fun z => η z * reference G z n) :
    energyTable G (ξ T) η n = average G (ξ T) η n := by
  obtain ⟨hi,he⟩ := change_integral p hg ⟨q.planar,q.circles⟩ hw hs h₁ h₂
  have hu : Integrable (fun z => η z * raw G (ξ T) z n) := hr.integrable
  change ((∫ z, η z * raw G (ξ T) z n) - ∫ z, η z * reference G z n) +
    relativeTable G (ξ T) η n = _
  have hd' : Integrable fun z => η z * raw G (ξ T) z n - η z * reference G z n := hu.sub hv
  have ht : Integrable fun z => η z * raw G (ξ T) z n - η z * reference G z n +
      η z * change G (ξ T) z n := hd'.add hi
  rw [← he,← integral_sub hu hv,← integral_add hd' hi,Measure.volume_eq_prod,integral_prod _ ht]
  unfold average
  refine integral_congr_ae (.of_forall fun θ => integral_congr_ae ?_)
  filter_upwards [ae_expansion q hg p.unit hn hd θ] with r hr'
  by_cases hz : (θ,r) ∈ patch
  · rw [hr' hz]
    ring
  have hh := image_eq_zero_of_notMem_tsupport (f := η) (x := (θ,r)) fun h => hz (hs h)
  rw [hh,zero_mul,zero_mul,zero_mul,zero_mul,sub_zero,add_zero]

open Critical Critical.Interaction NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {P : FieldLaw 2}

omit [TopologicalSpace.SeparableSpace H] in
private theorem short_mesh :
    ∀ᶠ j : ℕ in atTop, Short 1 (Loop.arc (2^j)) ∧ Short 1 (2*Loop.arc (2^j)) := by
  have ht := Loop.arc_tendsto.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℕ)))
  have hs : Tendsto (fun h : ℝ => 2*h) (𝓝[>] 0) (𝓝[>] 0) := by
    have hi : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using hi.const_mul 2,
      eventually_mem_nhdsWithin.mono fun _ hh => mul_pos two_pos hh⟩
  have hh := Latitude.eventually_short one_pos le_rfl
  exact (ht.eventually hh).and ((hs.comp ht).eventually hh)

omit [TopologicalSpace.SeparableSpace H] in
theorem mesh_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Weight η) (hs : tsupport η ⊆ patch)
    (hr : OnSource hν hS hp P (Reads η)) :
    OnSource hν hS hp P (fun G ξ _ _ => ∀ᶠ T in atTop,
      ∀ᶠ j : ℕ in atTop, energyTable G (ξ T) η (2^j) = average G (ξ T) η (2^j)) := by
  intro hP Δ hΔ hc t ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  let q := Rigid.Special.Axis.MagneticNet.Disk.source hν hS ha hl hn hu hW ht
    (fun n => Real.exp_neg (t n)) K
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hn hu hW ht fun n => Real.exp_neg (t n)
  have hd := scaled hν hS p P t ht hl hn U hu W hW K hD hY
  have hg := Disk.rotations hν hS hp hP Δ hΔ hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hv := Corner.polar_source hν hS hp (Disk.rotations hν hS hp) (prepared hν hS hp)
    hP Δ hΔ hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  obtain ⟨j₀,h₀⟩ := (hr hP Δ hΔ hc t ht hl hn U hu W hW ρ hρ x X r K hD hY).exists
  obtain ⟨_,_,hobs⟩ := Physical.observe hν q hu (Light.Plane.nested_le U hW) ht hd
  filter_upwards [h₀,eventually_ge_atTop 1] with T hT hT'
  filter_upwards [eventually_ge_atTop j₀,short_mesh] with j hj hh
  refine integral_table q (hv T hT') hg hd hw hs (pow_pos two_pos _) hh.1 hh.2 (hT j hj) ?_
  exact extend_signed (fun _ hw' hn' hs' =>
    hobs.vacuum_integrable hw' hn' hs' (pow_pos two_pos _)) hw hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Table
