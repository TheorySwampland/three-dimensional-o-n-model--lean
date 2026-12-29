module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Probe.Pose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Ratio.Joint.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Ratio.Isometry

/-! # A contractive local reading and its placement on a finite section -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate

open UniqueCFT.Entropy StatisticalMechanics
open Equator.Plane (Bit place)
open Equator.Plane.Bridge (Row)
open Recovery.Plane.Sheet.Mirror.Assembly (kernel)
open scoped Matrix.Norms.L2Operator

/-- A finite angular matrix of norm at most one, with an optional conjugation
of its scalar reading. -/
structure Probe (n : ℕ) where
  s : Finset Bit
  M : Matrix (Row s) (Row s) ℂ
  fit : ∀ j ∈ s, j.2 < n
  bound : ‖M‖ ≤ 1
  bar : Bool

namespace Probe

variable {n : ℕ}

def sites (P : Probe n) : Finset Sweep.Site := P.s.image Prod.fst

def region (P : Probe n) : Finset Sweep.Site := Angular.edgeNeighbourhood P.sites

theorem sites_subset_region (P : Probe n) : P.sites ⊆ P.region :=
  Angular.subset_edgeNeighbourhood _

/-- Extend the two angular sections to a spin field for a reading at time zero. -/
def layers (u v : Sweep.Site → Angular.Bits n) : SpinConfiguration 2 :=
  fun z => Angular.canonical n ((if z 0 = 0 then u else v) ![z 1, z 2])

theorem layers_zero (u v : Sweep.Site → Angular.Bits n) (z : Sweep.Site) :
    layers u v (place z) = Angular.canonical n (u z) := by
  have hz : ![z 0, z 1] = z := by
    funext j
    fin_cases j <;> rfl
  simp [layers, place, hz]

theorem layers_one (u v : Sweep.Site → Angular.Bits n) (z : Sweep.Site) :
    layers u v (place z + Pi.single 0 1) = Angular.canonical n (v z) := by
  have hz : ![z 0, z 1] = z := by
    funext j
    fin_cases j <;> rfl
  simp [layers, place, hz]

/-- The local scalar reading on two consecutive layers. -/
def read (P : Probe n) (u v : Sweep.Site → Angular.Bits n) : ℂ :=
  if P.bar then star (kernel P.M (layers u v)) else kernel P.M (layers u v)

theorem read_congr (P : Probe n) {u v u' v' : Sweep.Site → Angular.Bits n}
    (hu : ∀ z ∈ P.region, u z = u' z) (hv : ∀ z ∈ P.sites, v z = v' z) :
    P.read u v = P.read u' v' := by
  have h := Angular.kernel_local P.M (σ := layers u v) (τ := layers u' v')
    (fun z hz => by rw [layers_zero, layers_zero, hu z hz])
    (fun z hz => by rw [layers_one, layers_one, hv z hz])
  unfold read
  rw [h]

/-- Conjugate a reading without changing its marked sites. -/
def conjugate (P : Probe n) : Probe n := { P with bar := !P.bar }

theorem read_conjugate (P : Probe n) (u v : Sweep.Site → Angular.Bits n) :
    P.conjugate.read u v = star (P.read u v) := by
  cases h : P.bar <;> simp [read, conjugate, h]

/-- Place the probe on a finite periodic section, with an optional reversal
of the time step. -/
def mark (P : Probe n) (q : Pose) (b d : ℕ+) (hq : Set.InjOn (q.reduce b d) ↑P.region)
    (rev : Bool) : Angular.Mark n b d :=
  let X := Angular.Mark.ofMatrix (q.reduce b d) P.fit (hq.mono P.sites_subset_region) P.M P.bound
  let Y := if P.bar then X.conj else X
  if rev then Y.reverse else Y

theorem mark_support (P : Probe n) (q : Pose) (b d : ℕ+) (hq : Set.InjOn (q.reduce b d) ↑P.region)
    (rev : Bool) : (P.mark q b d hq rev).support = P.sites.image (q.reduce b d) := by
  cases hb : P.bar <;> cases rev <;>
    simp [mark, hb, Angular.Mark.ofMatrix, Angular.Mark.reverse, Angular.Mark.«conj», sites]

theorem mark_read (P : Probe n) (q : Pose) (b d : ℕ+) (hq : Set.InjOn (q.reduce b d) ↑P.region)
    (rev : Bool) (u v : Flat.Layer n b d) :
    (P.mark q b d hq rev).read u v =
      if rev then P.read (v ∘ q.reduce b d) (u ∘ q.reduce b d)
      else P.read (u ∘ q.reduce b d) (v ∘ q.reduce b d) := by
  let a := Angular.sectionAt (0 : Flat.Section b d) q.a
  have hred : q.reduce b d = Angular.sectionAt a ∘ Angular.changeSite q.e q.σ :=
    funext (q.reduce_eq b d)
  have hq' : Set.InjOn (Angular.sectionAt a ∘ Angular.changeSite q.e q.σ) ↑P.region := hred ▸ hq
  have hratio (x y : Flat.Layer n b d) :
      Chess.ratio (Flat.layer n b d) (Angular.matrixPeriod (q.reduce b d) P.fit P.M) x y =
        kernel P.M (layers (x ∘ q.reduce b d) (y ∘ q.reduce b d)) := by
    rw [hred]
    exact Angular.ratio_eq_kernel_isometry a q.e q.σ P.fit hq' P.M
      (layers_zero _ _) (layers_one _ _)
  cases hb : P.bar <;> cases rev <;>
    simp [mark, read, hb, Angular.Mark.ofMatrix, Angular.Mark.reverse, Angular.Mark.«conj», hratio]

end Probe
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate
end
