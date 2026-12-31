module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Section.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Section.Paid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Refinement.Estimate
import Mathlib.Tactic.Linarith

/-! A geometric bound on a bounded number of circular cuts
controls the error between any two readings whose widths are
comparable. Auxiliary balls do not appear in the hypothesis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Section

open Set Metric
open Refined.Cell (tile code index Resolves pack algebra anchor envelope)
open Refined.Refinement (live mem_live forget lift up)
open Refined.Valuation (Grid Strips)
open Refined.Boundary (band keep Slot Window)

variable {ι κ : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    {V A B E F U : Set ℂ} {z c : ℂ} {D : ι → Set ℂ} {L : κ → Set ℂ}
    {S T X Y : Finset (Finset ι)} {i : Finset ι}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H} {a b r s u : ℝ} {n m : ℕ}

variable {p q : Grid (Finset ι)} {h : Strips (Finset ι)} {k : ℕ}

open Refined.Parity (Tested Represents)
open UniqueCFT.Entropy.PulseWord.Algebra (chargeAt)
open Corner.Mix (reading)

variable {f : Finset (Finset ι) → ℝ}

open Refined.Reading (Mesh value Detects)
open Refined.Refinement (Extends Rates compatible joined Length left right)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)

variable {g : Finset (Finset κ) → ℝ} {G : Ground H}

theorem Bound.rates (h : Bound M x Ω (envelope u) E a b r)
    (m : Mesh M x Ω u a D f) (n : Mesh M x Ω u b L g)
    (hd : Resolves (envelope u) D E)
    (ha : Radials (envelope u) D a) (hb : Radials (envelope u) L b) :
    Rates M x Ω u D a L b E r := by
  let V := envelope u
  let W := Sum.elim D L
  let P := left D u a κ
  let Q := right L u b ι
  have w := joined m.chart n.chart
  have d : Extends M V D W Sum.inl := ⟨m.chart,w,fun _ => rfl⟩
  have e : Extends M V L W Sum.inr := ⟨n.chart,w,fun _ => rfl⟩
  have hp := Boundary.position d m.ratio m.step m.fine
  have hq := Boundary.position e n.ratio n.step n.fine
  have hl : Lines V W E a b P := radial_grid d ha m.step (.inl rfl)
  have hk : Lines V W E a b Q := radial_grid e hb n.step (.inr rfl)
  have hm : distance a b ≤ 3*(a/8) := mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num)
  have hn : distance a b ≤ 3*(b/8) := mul_le_mul_of_nonneg_left (min_le_right ..) (by norm_num)
  have h₁ : ∀ i j, P.separated i j → Cell.apart (tile V W) (distance a b) i j :=
    fun _ _ hi => d.apart hm _ _ (compatible m _ _ hi)
  have h₂ : ∀ i j, Q.separated i j → Cell.apart (tile V W) (distance a b) i j :=
    fun _ _ hi => e.apart hn _ _ (compatible n _ _ hi)
  intro l t _
  exact ⟨h.localized w t (d.resolves hd) hp (le_max_left ..) (d.finer m.fine) h₂ hl hk,
    h.localized w t (d.resolves hd) hq (le_max_right ..) (e.finer n.fine) h₁ hk hl⟩

variable [TopologicalSpace.SeparableSpace H] {C : ℝ}

theorem compare (w : Seamless (planeNet G.net)) (h : Corner.Circles G) (hs : 0 < s)
    (m : Mesh (placed (planeNet G.net) s) x G.vacuum u a D f)
    (n : Mesh (placed (planeNet G.net) s) x G.vacuum u b L g)
    (hd : ∀ i, Transverse.Circles (frontier (D i))) (he : ∀ j, Transverse.Circles (frontier (L j)))
    (hm : Cell.Fine (tile (envelope u) D) (a/8/4)) (hn : Cell.Fine (tile (envelope u) L) (b/8/4))
    (hy : Detects (planeNet G.net) x) (hv : Detects (planeNet G.net) G.vacuum)
    (ha : a ≤ 2*b) (hb : b ≤ 2*a)
    (hd₀ : Resolves (envelope u) D E) (he₀ : Resolves (envelope u) L E)
    (hl : Length E C) (hr : 0 ≤ r)
    (hm₀ : Radials (envelope u) D a) (hn₀ : Radials (envelope u) L b)
    (hc : Bound (placed (planeNet G.net) s) x G.vacuum (envelope u) E a b r) :
    let M := placed (planeNet G.net) s
    |Reading.value M x G.vacuum u a D f E - Reading.value M x G.vacuum u b L g E| * min a b ≤
      C * Boundary.multiplier 40 40 * r :=
  Refinement.estimate w h hs m n hd he hm hn hy hv ha hb hd₀ he₀ hl hr
    (hc.rates m n hd₀ hm₀ hn₀)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Section
