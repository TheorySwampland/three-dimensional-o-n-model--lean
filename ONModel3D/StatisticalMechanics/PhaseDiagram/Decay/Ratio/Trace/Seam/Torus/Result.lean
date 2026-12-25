module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Torus.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Torus.Connect
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Torus.Energy

/-! Every half-integer coordinate plane splits every dyadic torus into two halves,
plateau/seamfield.md. A translation leads to the plane at `-1 / 2`; the two sides of the
plane correspond to the two halves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam

open StatMech.FrontierA
open LayerBridge.Capacity (exchange)
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection)
open scoped InnerProductSpace NNReal

namespace Torus

variable {L : ℕ} {k : Fin 3} {h : ℤ}

/-- The first site above the plane at `h / 2`. -/
def base (k : Fin 3) (h : ℤ) : Site := Pi.single k ((h + 1) / 2)

def shift (L : ℕ) (k : Fin 3) (h : ℤ) : DyadicTorus L := dyadicProjection L (base k h)

/-- The site of the torus above or below the plane with a given label. -/
def place (up : Bool) (k : Fin 3) (h : ℤ) (x : Periodic.Half L k) : DyadicTorus L :=
  shift L k h + if up then x.1 else isingTorusReflectSite k x.1

theorem place_mirror (hh : Odd h) (y : Site) :
    dyadicProjection L ((Normal.axis k).mirror h y) =
      shift L k h + isingTorusReflectSite k (dyadicProjection L y - shift L k h) := by
  obtain ⟨c, rfl⟩ := hh
  have hc : (2 * c + 1 + 1) / 2 = c + 1 := by omega
  rw [Normal.axis_mirror]
  funext j
  rw [Pi.add_apply, reflect_apply, Pi.sub_apply]
  by_cases hj : j = k
  · subst hj
    simp only [shift, base, hc, dyadicProjection, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Pi.single_eq_same, axisReflection, ite_true]
    simp
    ring
  · simp [shift, base, dyadicProjection, axisReflection, hj]

theorem lower_of_lt {z : Site} (h0 : 0 ≤ z k) (h1 : z k < 2 ^ (L + 1)) :
    isingTorusInLowerHalf k (dyadicProjection L z) := by
  change ((z k : ℤ) : ZMod (2 ^ (L + 2))).val < 2 ^ (L + 1)
  have hp : (2 : ℤ) ^ (L + 2) = 2 * 2 ^ (L + 1) := pow_succ' 2 (L + 1)
  zify
  rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 (by push_cast; omega)]
  exact h1

theorem place_above (hh : Odd h) {y : Site} (h0 : h ≤ 2 * y k)
    (h1 : 2 * y k - h < 2 ^ (L + 2)) :
    ∃ x : Periodic.Half L k, place true k h x = dyadicProjection L y := by
  obtain ⟨c, rfl⟩ := hh
  have hp : (2 : ℤ) ^ (L + 2) = 2 * 2 ^ (L + 1) := pow_succ' 2 (L + 1)
  have he : (y - base k (2 * c + 1)) k = y k - (c + 1) := by
    rw [Pi.sub_apply, base, Pi.single_eq_same]
    omega
  refine ⟨⟨dyadicProjection L (y - base k (2 * c + 1)), lower_of_lt ?_ ?_⟩, ?_⟩
  · omega
  · omega
  · change shift L k (2 * c + 1) + dyadicProjection L (y - base k (2 * c + 1)) = _
    rw [map_sub, shift, add_sub_cancel]

theorem place_swap (up : Bool) (x : Periodic.Half L k) :
    place (!up) k h x = shift L k h +
      isingTorusReflectSite k (place up k h x - shift L k h) := by
  cases up <;> simp [place]

theorem place_below (hh : Odd h) {y : Site} (h0 : 2 * y k ≤ h)
    (h1 : h - 2 * y k < 2 ^ (L + 2)) :
    ∃ x : Periodic.Half L k, place false k h x = dyadicProjection L y := by
  have he : (Normal.axis k).mirror h y k = h - y k := by
    rw [Normal.axis_mirror]
    simp [axisReflection]
  obtain ⟨x, hx⟩ := place_above (L := L) hh (y := (Normal.axis k).mirror h y)
    (by rw [he]; omega) (by rw [he]; omega)
  refine ⟨x, (place_swap true x).trans ?_⟩
  rw [hx, place_mirror hh]
  simp

theorem place_bijective (up : Bool) :
    Function.Bijective (Sum.elim (place (L := L) up k h) (place (!up) k h)) := by
  have he : Function.Bijective (Sum.elim (place (L := L) true k h) (place false k h)) := by
    have := ((Periodic.halfEquiv L k).trans (Equiv.addLeft (shift L k h))).bijective
    convert this using 1
    funext x
    cases x <;> rfl
  cases up
  · convert he.comp (Equiv.sumComm (Periodic.Half L k) (Periodic.Half L k)).bijective using 1
    funext x
    cases x <;> rfl
  · exact he

theorem place_energy {N : ℕ+} (up : Bool) (η : DyadicTorus L → Spin N) :
    torusEnergy (dyadicProjection L) η =
      exchange (source (k := k)) target (fun _ => 1) (η ∘ place up k h) +
      exchange (source (k := k)) target (fun _ => 1) (η ∘ place (!up) k h) +
      ∑ x : Periodic.Half L k, (crossing k x.1 : ℝ) *
        ⟪(η (place up k h x)).val, (η (place (!up) k h x)).val⟫_ℝ := by
  rw [← torusEnergy_shift (dyadicProjection L) (shift L k h) η, energy_split k]
  cases up
  · rw [add_comm (exchange _ _ _ _)]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    rw [real_inner_comm]
    rfl
  · rfl

end Torus

open Torus

theorem odd_height (up : Bool) {m : ℤ} (hm : Odd m) : Odd (height up m) := by
  cases up
  · exact hm
  · exact hm.neg

/-- The two halves of a dyadic torus on the sides of a half-integer plane. -/
def halves (L : ℕ) (k : Fin 3) (up : Bool) {m : ℤ} (hm : Odd m) :
    Halves L k up m (Periodic.Half L k) (Edge L k) where
  u := Torus.source
  v := Torus.target
  b x := crossing k x.1
  lower := place up k (height up m)
  upper := place (!up) k (height up m)
  bijective := place_bijective up
  energy := place_energy up
  connected := Torus.connected
  mirror x y hy := by rw [place_mirror (odd_height up hm), hy, place_swap]
  cover y hy hd := by
    rw [abs_lt] at hd
    cases up
    · exact place_below (odd_height false hm) hy (by omega)
    · exact place_above (odd_height true hm) hy (by omega)

theorem exists_halves (L : ℕ) (k : Fin 3) (up : Bool) {m : ℤ} (hm : Odd m) :
    ∃ (I E : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Fintype E),
      Nonempty (Halves L k up m I E) :=
  ⟨Periodic.Half L k, Edge L k, inferInstance, inferInstance, inferInstance, ⟨halves L k up hm⟩⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam
end
