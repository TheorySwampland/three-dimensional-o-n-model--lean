module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Protect.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical.Away
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Prepared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Axial

/-! A local operator killing the vacuum kills every sufficiently distant heated preparation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Protect

open Filter MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Light (Index mesh)
open Light.Ultra (operator operators vector)
open Light.Plane (nested nested_le Hilbert toWhole observe time count family Whole)
open Cone.Ray (Ambient smooth)
open scoped Topology ComplexInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "H" => Hilbert hν (nested_le U hW) ht
local notation "J" => toWhole hν hW ht
local notation "τ" => time hν (nested_le U hW) ht
local notation "Ω" => Light.Plane.origin hν (nested_le U hW) ht
local notation "V∞" => nested U W
local notation "hV" => nested_le U hW

open Light.Plane (origin Prepared localNet rectangle)
open Cone.Physical
local notation "net" => localNet hν hV ht
local notation "tr[" u "]" => shift hν hW ht u
local notation "nullOn" => Kills hν hV ht

theorem annihilate (h : Lower.Surface.Axial hν hV ht) {a b : ℂ}
    {X : H →L[ℂ] H} (hX : X ∈ net (rectangle a b)) (hz : X Ω = 0)
    {x : H} (hx : Prepared hν hV ht x) :
    ∀ᶠ u : ℝ in atTop, nullOn X (tr[(u:ℂ)] x) := by
  induction hx with
  | vacuum =>
    refine .of_forall fun u => ?_
    rw [shift_origin]
    exact kills_origin hν hV ht hz
  | @delay x _ s hs ih =>
    have hs' : 0 ≤ ((s:ℂ)*Complex.I).im := by simpa using hs.le
    filter_upwards [ih] with u hu
    rw [show tr[(u:ℂ)] (τ ((s:ℂ)*Complex.I) x) = τ ((s:ℂ)*Complex.I) (tr[(u:ℂ)] x) from
      DFunLike.congr_fun (shift_time hν hW ht (u:ℂ) hs').eq _]
    exact delay hν hV ht hu hs'

  | @insert x _ s hs P Y hP hY ih =>
    have hs' : 0 ≤ ((s:ℂ)*Complex.I).im := by simpa using hs.le
    filter_upwards [ih,away hν hW ht hP hY b.re] with u hu hy
    obtain ⟨c,d,hbc,hy⟩ := hy
    obtain ⟨δ,hδ,hc⟩ := h a b c d hbc
    let Z := observe hν hV ht Y
    have hk := insert hν hV ht hu hδ _ (fun v hv => hc v hv X hX _ hy)
    have he : (tr[(u:ℂ)] * Z * tr[-(u:ℂ)]) (tr[(u:ℂ)] x) = tr[(u:ℂ)] (Z x) := by
      change ((tr[(u:ℂ)] * Z * tr[-(u:ℂ)]) * tr[(u:ℂ)]) x = _
      rw [mul_assoc,← shift_add,neg_add_cancel,shift_zero,mul_one]
      rfl
    rw [he] at hk
    rw [show tr[(u:ℂ)] (τ ((s:ℂ)*Complex.I) (Z x)) =
        τ ((s:ℂ)*Complex.I) (tr[(u:ℂ)] (Z x)) from
      DFunLike.congr_fun (shift_time hν hW ht (u:ℂ) hs').eq _]
    exact delay hν hV ht hk hs'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Protect
end
