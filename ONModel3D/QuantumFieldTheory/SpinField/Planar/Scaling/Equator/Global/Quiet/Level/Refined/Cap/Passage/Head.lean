module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Passage.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Chart.Path

/-! Each exterior term of a disk has its actual limit, including all relative corrections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Passage


open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Level.Read (SlitBound slit_prepared)
open Level.Read.Mix (gain direction norm_direction)
open Refined.Cell (tile index Resolves algebra envelope wide sheets)
open Refined.Transverse (Circles Geometry pack_single)
open scoped Topology ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Ω x y : H} {X : ℕ → H} {P Q R B E L A : VonNeumannAlgebra H}
    {M : Set ℂ → VonNeumannAlgebra H} {s t C u : ℝ}

variable [TopologicalSpace.SeparableSpace H]
    {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {N S T V : Set ℂ} {c p : ℂ} {b d r : ℝ}
local notation "M₀" => planeNet G.net
local notation "W" => placed (planeNet G.net) s

open Metric

omit [TopologicalSpace.SeparableSpace H] in
theorem Information.swap (h : Information Q P X x)
    (hx : ‖x‖ = 1) (hy : ∀ n, ‖X n‖ = 1) (ha : Apart Q P) : Information P Q X x := by
  refine ⟨h.finite.swap hx ha,fun n => (h.all n).swap (hy n) ha,?_⟩
  rw [← mutual_swap hx ha]
  exact h.limit.congr fun n => mutual_swap (hy n) ha

theorem placed_disk (m : Seamless M₀) (hc : Corner.Circles G) (hr : Read.Dyadic.Regional G)
    (hs : 0 < s) (p : ℂ) (hb : 0 < b) (he : b < r) (hv : Stream (W (ball p r)) G.vacuum X x C) :
    Information (W (ball p b)) (W (ball p r)).commutant X x := by
  rw [Scalar.position hs] at hv
  rw [Scalar.position hs,Scalar.position hs]
  exact (disk m hc hr _ (mul_pos hs hb) (mul_lt_mul_of_pos_left he hs) hv).swap hv.unit hv.units
    (anti (m.planar.isotone (ball_subset_ball (mul_le_mul_of_nonneg_left he.le hs.le))))

theorem exterior (m : Seamless M₀) (hc : Corner.Circles G) (hr : Read.Dyadic.Regional G)
    (hs : 0 < s) (p : ℂ) (hb : 0 < b) (he : b < r) (hΩ : ‖G.vacuum‖ = 1)
    (hv : Stream (W (ball p r)) G.vacuum X x C) :
    Tendsto (fun n => Form.exterior (W (ball p b)) (W (ball p r)) (X n) G.vacuum)
      atTop (𝓝 (Form.exterior (W (ball p b)) (W (ball p r)) x G.vacuum)) := by
  have hi := (placed_disk m hc hr hs p hb he hv).limit
  have ht := (m.placed hs).planar.isotone (ball_subset_ball (x := p) he.le)
  have hh := ((hi.add (hv.relative hΩ ht)).add (hv.relative hΩ le_rfl)).sub
    (hv.relative hΩ (truncateRail_le _ (W (ball p b))))
  rw [Form.exterior,Read.Mix.value_unit hv.unit]
  exact hh.congr fun n => by rw [Form.exterior,Read.Mix.value_unit (hv.units n)]

variable {i o : ℝ}

theorem front (m : Seamless M₀) (hc : Corner.Circles G) (hr : Read.Dyadic.Regional G)
    (hs : 0 < s) (p : ℂ) (hi : 0 < i) (hb : i < b) (ho : b < o) (hΩ : ‖G.vacuum‖ = 1)
    (hv : Stream (W (ball p o)) G.vacuum X x C) :
    Tendsto (fun n => Window.front W (X n) G.vacuum p b i o)
      atTop (𝓝 (Window.front W x G.vacuum p b i o)) := by
  have ht := (m.placed hs).planar.isotone (ball_subset_ball (x := p) ho.le)
  have h₁ := exterior m hc hr hs p hi hb hΩ (hv.mono ht)
  have h₂ := exterior m hc hr hs p (hi.trans hb) ho hΩ hv
  have h₃ := exterior m hc hr hs p hi (hb.trans ho) hΩ hv
  have h₄ := hv.relative hΩ ((m.placed hs).planar.isotone (empty_subset (ball p o)))
  unfold Window.front Window.head Local.rail
  exact (((((h₁.add h₂).sub h₃).sub ((hv.limit.norm.pow 2).mul_const _)).add h₄).div_const 2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Passage
end
