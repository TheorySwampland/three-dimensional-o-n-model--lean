module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Route
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Launch
import Mathlib.Tactic.Positivity

/-! Install marked packet histories as a launch for the original physical experiment. The first register update already carries every deleted support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T : Finset (Finset Site)}
    {C : Finset (Finset (Finset Site))} {Y : Finset Site}

open Vacuum (available distant)
variable {M : Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Count (Connected)
open Real (exp)

open Vacuum (pieces)
open Attach (Layers)
variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {U : Tilt A} {t : ℂ} {j n k L : ℕ} {B c a K v : ℝ}

open Metric
open Attach (Launch starts remote)

variable {R : Register Site} {f : Test A} {V : Finset Site} {y : ℂ}

def remaining (U : Tilt A) (hH : 0 ≤ H) (R : Register Site) (V : Finset Site) :=
  pieces (lattice H) (remote U (grid U.zone hH) (R.current 0) V)

theorem initial_layer [MeasurableSingletonClass A] (hH : 0 ≤ H)
    (x : Tower U t H m n k c)
    (hb : 0 ≤ B) (hv : 0 ≤ v) (hr : ∀ i, R.parent i = Block.index 0 m)
    (h : Route x B v 1 (firstRegister R m V) (remaining U hH R V) (modified U t f V) y) :
    Layers k n (capacity H) B c v 1 (firstRegister R m V)
      (Attach.observe U t f (Attach.choice U t V *
        Attach.sheet U t (remote U (grid U.zone hH) (R.current 0) V))) y := by
  have hd : remaining U hH R V ⊆ x.labels 1 := by
    rw [Tower.labels,x.start]
    rw [remaining,remote,far (S := U.zone) (J := grid U.zone hH) Subset.rfl]
    intro X hx
    obtain ⟨hs,ha⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp hs).trans (filter_subset _ _)),ha⟩
  have he : available (lattice H) (title m) (x.labels 1)
      ((firstRegister R m V).current 1) ⊆ remaining U hH R V := by
    rw [Tower.labels,x.start]
    exact first_available U x.geometry (hr 0) V
  rw [original U t hH]
  have hl := h.layers hb hv hr le_rfl hd he
  rw [Tower.labels,x.start,x.first] at hl
  exact hl

def launch [MeasurableSingletonClass A] (hH : 0 ≤ H)
    {s C : ℝ} {D a : ℕ} (hn : 0 < n) (hr : ∀ i, R.parent i = Block.index 0 m)
    (hs : 2*capacity H*C*s ≤ 1) (hc : exp 2 ≤ C) (hb : 0 ≤ B)
    (hB : 2*capacity H*C*D ≤ B)
    (hd : ∑ j ∈ range n, (R.stops j).card ≤ D*(a+1)) (hf : Reflect.Readout.Reads U.zone f)
    (q : Finset Site → ℂ → ℂ)
    (hq : ∀ V ∈ starts (grid U.zone hH) R U.zone, AnalyticOnNhd ℂ (q V) (ball 0 s))
    (x : ∀ t ∈ ball (0:ℂ) s, Tower U t H m n k c)
    (hh : ∀ t, ∀ ht : t ∈ ball (0:ℂ) s, ∀ V ∈ starts (grid U.zone hH) R U.zone,
      Route (x t ht) B (C*‖t‖) 1 (firstRegister R m V) (remaining U hH R V)
        (modified U t f V) (q V t)) :
    Launch U f s B c k a where
  grid := grid U.zone hH
  register := R
  parent := Block.index 0 m
  depth := n
  live := hn
  L := capacity H
  capacity := grid_capacity _ hH
  C := C
  D := D
  small := hs
  rate := hc
  cost := hB
  count := hd
  read := hf
  g := q
  analytic := hq
  more t ht V hv := initial_layer hH (x t ht) hb
    (mul_nonneg ((Real.exp_pos _).le.trans hc) (norm_nonneg _)) hr (hh t ht V hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
