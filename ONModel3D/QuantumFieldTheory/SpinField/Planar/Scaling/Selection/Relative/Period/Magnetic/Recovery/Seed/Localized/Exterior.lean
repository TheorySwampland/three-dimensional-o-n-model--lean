module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Sweep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed.Mark
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Letter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Read the finite central test and the exterior marks on one common cylinder, then take the normalized limit on the actual quantized lattice sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open Module MvPowerSeries Finset Filter
open LocalTest (regular blend)
open Selection.Return.Local
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous

open Selection.Return.Local.Response (Moves weigh lower)
open Selection.Return.Local.Pair (jetRead)
open Band (Spectrum)

variable (w : Neutral s) {n N : ℕ}
    (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n)


open Letter.Period.Magnetic.Short (Cloud region origin snap)
open Product (joint)
open Smooth (Available Label batch sites kernel)
open Selection.Return.Local.Response (Settles)
open Letter.Packet.Field.Low (Outer)
local notation "b" => (width m : ℝ)
variable {a M} {q : ℕ} {V : Spectrum s 3} {x : Cloud q}
    {he : Outer v} {z : Level s he 3} (p : Projection z)

open Product (indices groupedSeries)
open Speed.Depth.Radial.Magnetic.Word.Seed (pure_product)
open Letter.Period.Magnetic.Short (Advances)
open MeasureTheory
variable {law : Letter.Pattern A → Jet ℂ n}
    (hl : ∀ t, jetRead a M (lower a M ψ)
      (a.eval M (Letter.Center.Test.words v.estimates s.dynamics.Q t)) = law t)
local notation "Φ" => jetRead a M (lower a M ψ)

include hl in
theorem test_eq {D : Finset Site} (f : (↥D → A) → ℝ)
    (g : Fin q → regular v.fixed) (y : Fin q → Site)
    (hf : ∀ᵐ ω ∂v.q.toMeasure, f (D.restrict ω) =
      ∏ i, (shiftMap v.fixed v.homogeneous (y i) (g i)).val ω)
    {H : Fin r → Test} {G : Fin r → (↥(box N) → A) → R}
    (hw : ∀ i, Written (H i) (G i)) :
    test f (insertAt law (combine a M ψ u G) 0) =
      ∑ j, u j * Φ (Product.joint a M (Fin.cons (H j)
        (fun i => embed (g i)) : Fin (q+1) → Test) (Fin.cons 0 y)) := by
  obtain ⟨z,hz⟩ := pure_product s g y (indices q)
  have hh := Response.grouped_ae y s (fun i => embed (g i)) (indices q)
  simp only [hz,initial,Product.indices_prod] at hh
  have he : ⇑z.val =ᵐ[v.q.toMeasure] f ∘ D.restrict := hh.trans (Filter.EventuallyEq.symm hf)
  rw [insert_test ψ u hl f z he hw]
  simp only [Response.joint_raw,hz]

variable {t : MvPowerSeries (Fin r) ℝ} {α : ℝ}

include hl in
theorem probe (ha : Available s) (ht : constantCoeff t = b^(-Δ))
    {P : Fin q → Label s} (hp : ∀ i, Advances a M (a.eval M t) (P i))
    (hu : Moves a M w ψ u) (hα : Δ < α) (hd : α ≤ 3)
    {G : Fin r → (↥(box N) → A) → R} (hs : Seeded a M w V N G)
    (hx : Function.Injective (origin x)) (hP : ∀ i, V.Above a M Δ (batch P 0 i))
    (g : Fin q → regular v.fixed) (hg : ∀ i, V.Above a M Δ (embed (g i)))
    (he : ∀ i, V.Above a M α (embed (g i)-batch P 0 i))
    {D : ℕ → Finset Site} (f : ∀ d, (↥(D d) → A) → ℝ)
    (hf : ∀ d, ∀ᵐ ω ∂v.q.toMeasure, f d ((D d).restrict ω) =
      ∏ i, (shiftMap v.fixed v.homogeneous (sites (snap m d x) i) (g i)).val ω)
    (L : Dual ℝ (Jet ℂ n)) :
    Tendsto (fun d => L (Φ (price a M t q)^d * test (f d) (insertAt law (combine a M ψ u G) 0)))
      atTop (𝓝 (L (∑ j, u j * Φ
        (kernel a M (Fin.cons (Smooth.neutral p w j) P) (region (origin x)))))) := by
  obtain ⟨H,hH,hg'⟩ := hs.test
  have h := sweep w p ha ht hp hu hα hd hH hx hP (fun i => embed (g i)) hg he L univ
  have hq : trial P (fun i => embed (g i)) univ = fun i => embed (g i) :=
    funext fun i => ite_eq_left (mem_univ i)
  rw [hq] at h
  refine h.congr fun d => ?_
  rw [test_eq ψ u hl (f d) g _ (hf d) hg',mul_sum,map_sum]
  refine sum_congr rfl fun j _ => ?_
  change L (u j * Φ (mixed a M t x _ (H j) d)) = _
  rw [mixed,Short.snap_origin,map_mul Φ,map_pow Φ,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
