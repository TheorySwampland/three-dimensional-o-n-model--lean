module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Magnetic.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Vacuum
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Full.Compress
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The magnetic multipliers form a maximal abelian algebra on the
physical space of every realizing grid. Two distant squares with regular
sides split the vacuum. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Magnetic

open Critical Scaling Filter MeasureTheory Set StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Plane.Bridge (Config)
open Scaling.Equator.Loop.Time
open Light.Plane (nested nested_le origin localNet Hilbert)
open Lower.Contact (openSquare squareUnion)
open Lower.Frame (Halo)
open Recovery.Plane.Embedding (j)
open Diagonal (net)
open scoped Topology

private def pair (b : Bool) : Halo := ⟨{if b then 10 else 0}, 1, one_pos⟩

private theorem hole_eq (b : Bool) (t : ℝ) :
    (pair b).hole t = openSquare (if b then 10 else 0) (3/2-t/4) := by
  simp [pair, Halo.hole, squareUnion]

private theorem hole_closure (b : Bool) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    closure ((pair b).hole t) ⊆ openSquare (if b then 10 else 0) 2 := by
  obtain ⟨_, h₁, h₂⟩ := (pair b).bounds ht
  refine (h₁.trans (subset_closure.trans h₂)).trans (subset_of_eq ?_)
  simp [pair, squareUnion]

private theorem square_bounded (z : ℂ) (r : ℝ) : Bornology.IsBounded (openSquare z r) := by
  refine (Metric.isBounded_ball (x := z) (r := r+r)).subset fun w hw => ?_
  rw [Metric.mem_ball, dist_eq_norm]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (add_lt_add hw.1 hw.2)

private theorem squares_disjoint : Disjoint (openSquare 0 2) (openSquare 10 2) := by
  refine Set.disjoint_left.mpr fun w h h' => ?_
  have h₁ := (abs_lt.mp h.1).2
  have h₂ := (abs_lt.mp h'.1).1
  norm_num at h₁ h₂
  linarith only [h₁, h₂]

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

include r hν hS ha hl hn hW ht he in
/-- Two distant squares have regular exteriors, separately and together. -/
private theorem windows : ∃ X Y : Set ℂ,
    (IsOpen X ∧ X.Nonempty ∧ Bornology.IsBounded X) ∧ (IsOpen Y ∧ Y.Nonempty ∧ Bornology.IsBounded Y) ∧
      Disjoint (closure X) (closure Y) ∧ Regular ρ ν μ π G a X ∧ Regular ρ ν μ π G a (X ∪ Y) := by
  have hi := Sheet.Exchange.expands_of_strip r hν hS ha hl hn hW ht he
    (fun _ h => Light.Slab.Band.estimate.strip hν hW (ht.mono_left h))
  obtain ⟨s, hs, hsm⟩ := Halo.simultaneous (K := Unit) μ fun _ => pair
  have reg (I : Set Bool) : Regular ρ ν μ π G a (Halo.holes pair I s) :=
    Halo.exterior r hν hS ha hl hn hi (hsm ()) I
  have bd (b : Bool) : Bornology.IsBounded ((pair b).hole s) :=
    (square_bounded _ 2).subset (subset_closure.trans (hole_closure b hs))
  have ne (b : Bool) : ((pair b).hole s).Nonempty := by
    refine ⟨if b then 10 else 0, ?_⟩
    rw [hole_eq]
    have h : 0 < 3/2-s/4 := by linarith only [hs.2]
    exact ⟨by rwa [sub_self, abs_zero], by rwa [sub_self, abs_zero]⟩
  have h₁ : Halo.holes pair {false} s = (pair false).hole s := by
    simp only [Halo.holes, mem_singleton_iff, iUnion_iUnion_eq_left]
  have h₂ : Halo.holes pair univ s = (pair false).hole s ∪ (pair true).hole s := by
    ext w
    simp [Halo.holes]
  exact ⟨_, _, ⟨(pair false).hole_open s, ne false, bd false⟩, ⟨(pair true).hole_open s, ne true, bd true⟩,
    squares_disjoint.mono (hole_closure false hs) (hole_closure true hs), h₁ ▸ reg {false}, h₂ ▸ reg univ⟩

local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "P" => Light.Plane.realize hν v₀ τ
local notation "N" => localNet hν v₀ τ
local notation "J" => j r hν hS ha hl hn hu v₀ ht he

private theorem compressed {X : Set ℂ} (oX : IsOpen X) (nX : X.Nonempty) (bX : Bornology.IsBounded X)
    (hX : Regular ρ ν μ π G a X) (f : Law.FunctionSpace) (hf : ∀ p w, |f p w| ≤ 1)
    (ho : Law.Outside (nested U W) a X f) :
    Light.Recover.pullback P (Law.op (nested U W) f hf) ∈ net P N J := by
  obtain ⟨b, _, hb, hred⟩ := Diagonal.compress r hν hS ha hl hn hu hW ht he oX nX bX hX f hf ho
  rw [hb]
  exact hred.mem

private theorem of_windows {X Y : Set ℂ} (oX : IsOpen X) (nX : X.Nonempty) (bX : Bornology.IsBounded X)
    (oY : IsOpen Y) (nY : Y.Nonempty) (bY : Bornology.IsBounded Y) (hc : Disjoint (closure X) (closure Y))
    (hX : Regular ρ ν μ π G a X) (hZ : Regular ρ ν μ π G a (X ∪ Y))
    (h : ∀ f hf, Law.Outside (nested U W) a X f →
      Light.Recover.pullback P (Law.op (nested U W) f hf) ∈ net P N J) :
    Light.Symmetry.Magnetic (origin hν v₀ τ) N J (net P N J) :=
  have hd : Disjoint X Y := hc.mono subset_closure subset_closure
  of_split r hν hS ha hl hn hu hW ht he hd oX nX bX oY nY bY h
    (Collar.vacuum_mem r hν hS ha hl hn hu hW ht he oX bX hc hd (Or.inl (bX.union bY)) hX hZ)

/-- On every realizing grid the bounded local magnetic multipliers generate
an algebra equal to its commutant, whose vacuum orbit is the magnetic space. -/
theorem magnetic : Light.Symmetry.Magnetic (origin hν v₀ τ) N J (net P N J) := by
  obtain ⟨X, Y, ⟨oX, nX, bX⟩, ⟨oY, nY, bY⟩, hc, hX, hZ⟩ := windows r hν hS ha hl hn hW ht he
  exact of_windows r hν hS ha hl hn hu hW ht he oX nX bX oY nY bY hc hX hZ
    (compressed r hν hS ha hl hn hu hW ht he oX nX bX hX)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Magnetic
