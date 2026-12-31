module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Angular.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Transverse.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Transverse.Close
import Mathlib.Tactic.Ring

/-! # Pressure bound for an open path with transverse marks -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate.Transverse

open Equator.Loop.Time
open Light.Slab
open Light.Slab.Plate (Transverse Pose)
open Light.Slab.Plate.Transverse (height sideProbe)
open Matrix
open scoped Classical ComplexOrder Matrix.Norms.L2Operator

section
variable (β : Length.Band) {n : ℕ} {B d : ℕ+}

/-- Read the two columns, in the order specified by the probe. -/
def value (M : Transverse n B) (h : ℕ) (x : Fin (h+1) → Flat.Layer n B d) : ℂ :=
  if M.rev then read β M.probe (M.column h x (M.cut+1)) (M.column h x M.cut)
  else read β M.probe (M.column h x M.cut) (M.column h x (M.cut+1))

/-- A probe is one of the ordinary transfer marks after exchanging axes.
The reflected half uses its conjugate and its spatial reflection. -/
theorem mark_read (M : Transverse n B) (h : ℕ) (hh : 0 < h) (side : Bool)
    (hpos : ∀ z ∈ M.probe.region, 2 ≤ M.pose.atSite z 0 ∧ M.pose.atSite z 0 ≤ (h:ℤ)-2)
    (hq : Set.InjOn ((M.sidePose side).reduce (height h hh) d) ↑(M.sideProbe side).region)
    (x : ZMod (2*h) → Flat.Layer n B d) :
    (mark β (M.sideProbe side) (M.sidePose side) (height h hh) d hq M.rev).read
        (Flat.swapPath x M.cut) (Flat.swapPath x (M.cut+1)) =
      if side then star (value β M h (fun j => x (-(j.val : ZMod (2*h)))))
      else value β M h (fun j => x j.val) := by
  let x' : ZMod (height h hh).val → Flat.Layer n B d := x
  let a (c : ZMod B.val) z := Flat.swapPath x' c
    ((M.sidePose side).reduce (height h hh) d z)
  let y : Fin (h+1) → Flat.Layer n B d :=
    if side then (fun j => x (-(j.val : ZMod (2*h)))) else (fun j => x j.val)
  have ha (c : ZMod B.val) (z : UniqueCFT.Entropy.Sweep.Site) (hz : z ∈ M.probe.region) :
      a c z = M.column h y c z := by
    have hz' := hpos z hz
    have hcast : ((Angular.cellIndex h (M.pose.atSite z 0)).val : ZMod (height h hh).val) =
        (M.pose.atSite z 0 : ZMod (height h hh).val) := by
      rw [Angular.cellIndex_val (by omega), ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    cases side
    · change Flat.swapPath x' c (M.pose.reduce (height h hh) d z) =
        x' (Angular.cellIndex h (M.pose.atSite z 0)).val (c, (M.pose.atSite z 1 : ZMod d.val))
      rw [Flat.swapPath_apply, Pose.reduce_apply]
      rw [hcast]
    · change Flat.swapPath x' c (M.pose.mirrorX.reduce (height h hh) d z) =
        x' (-(↑(Angular.cellIndex h (M.pose.atSite z 0)).val : ZMod (height h hh).val))
          (c, (M.pose.atSite z 1 : ZMod d.val))
      rw [Flat.swapPath_apply, Pose.reduce_mirrorX, Pose.reduce_apply]
      rw [hcast]
  have hread (c e : ZMod B.val) :
      read β M.probe (a c) (a e) = read β M.probe (M.column h y c) (M.column h y e) :=
    read_congr β M.probe (ha c) (fun z hz => ha e z (M.probe.sites_subset_region hz))
  have hside (c e : ZMod B.val) :
      read β (M.sideProbe side) (a c) (a e) =
        if side then star (read β M.probe (M.column h y c) (M.column h y e))
        else read β M.probe (M.column h y c) (M.column h y e) := by
    cases side <;> simp [sideProbe, read_conjugate, hread]
  rw [Strip.Plate.mark_read]
  change (if M.rev then read β (M.sideProbe side) (a (M.cut+1)) (a M.cut)
    else read β (M.sideProbe side) (a M.cut) (a (M.cut+1))) = _
  rw [hside, hside]
  cases side <;> cases hr : M.rev <;> simp [y, value, hr]

end

/-- Reflecting the open path doubles its height. After exchanging axes,
the unmarked transverse interval controls the trace of the closed path. -/
theorem open_bound {β : Length.Band} {n : ℕ} {B d : ℕ+} {I : Type*}
    (S : Finset I) (M : I → Transverse n B) (h : ℕ) (hh : 0 < h)
    (hpos : ∀ i ∈ S, ∀ z ∈ (M i).probe.region,
      2 ≤ (M i).pose.atSite z 0 ∧ (M i).pose.atSite z 0 ≤ (h:ℤ)-2)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (M i).cut = (M j).cut →
      Disjoint ((M i).probe.region.image ((M i).pose.reduce (height h hh) d))
        ((M j).probe.region.image ((M j).pose.reduce (height h hh) d)))
    (hreg : ∀ i ∈ S, Set.InjOn ((M i).pose.reduce (height h hh) d) ↑(M i).probe.region)
    {r N : ℕ} {a : ℝ} (hr : 0 < r) (hrB : r ≤ B.val)
    (hgap : ∃ c : ZMod B.val, ∀ i ∈ S, ∀ t : ℕ, t < r → (M i).cut ≠ c+t)
    (hPrice : Strip.Band.Price β n r N a) (hBN : B.val ≤ N)
    (hd : r ≤ d.val) (hdN : d.val ≤ N) (hhR : r ≤ 2*h) (hhN : 2*h ≤ N) :
    ‖Chess.openPath (Strip.Flat.layer β n B d) h (fun x => ∏ i ∈ S, value β (M i) h x)‖ ≤
      Real.exp (h * (B.val * (d.val * a))) := by
  let H := height h hh
  let J := ↥S × Bool
  let P (i : J) := (M i.1).sideProbe i.2
  let Q (i : J) := (M i.1).sidePose i.2
  let p (i : J) := (M i.1).cut
  have hP (i : J) : (P i).region = (M i.1).probe.region := by
    rcases i with ⟨i, side⟩
    cases side <;> rfl
  have hQ (i : J) : Set.InjOn ((Q i).reduce H d) ↑(P i).region := by
    rw [hP]
    rcases i with ⟨i, side⟩
    cases side
    · exact hreg i i.property
    · exact (M i).pose.mirrorX_reduce_inj (hreg i i.property)
  let W (i : J) := mark β (P i) (Q i) H d (hQ i) (M i.1).rev
  have hseparated (i j : J) (hij : i ≠ j) (hp : p i = p j) :
      Disjoint ((P i).region.image ((Q i).reduce H d)) ((P j).region.image ((Q j).reduce H d)) := by
    rw [hP i, hP j]
    obtain ⟨i, bi⟩ := i
    obtain ⟨j, bj⟩ := j
    cases bi <;> cases bj
    · exact hsep i i.property j j.property (fun he => hij (Prod.ext (Subtype.ext he) rfl)) hp
    · exact Pose.disjoint_reduce_mirrorX h hh (hpos i i.property) (hpos j j.property)
    · exact (Pose.disjoint_reduce_mirrorX h hh (hpos j j.property) (hpos i i.property)).symm
    · exact Pose.disjoint_mirrorX_reduce
        (hsep i i.property j j.property (fun he => hij (Prod.ext (Subtype.ext he) rfl)) hp)
  have hW : ∀ i ∈ (Finset.univ : Finset J), ∀ j ∈ (Finset.univ : Finset J), i ≠ j → p i = p j →
      Disjoint (W i).support (Angular.periodNeighbourhood (W j).support) := by
    intro i _ j _ hij he
    change Disjoint (mark β (P i) (Q i) H d (hQ i) (M i.1).rev).support
      (Angular.periodNeighbourhood (mark β (P j) (Q j) H d (hQ j) (M j.1).rev).support)
    rw [mark_support, mark_support]
    exact (hseparated i j hij he).mono
      (Finset.image_subset_image (P i).sites_subset_region)
      ((Q j).periodNeighbourhood_image (P j).sites)
  have hgap' : ∃ c : ZMod B.val, ∀ i ∈ (Finset.univ : Finset J), ∀ t : ℕ, t < r → p i ≠ c+t := by
    obtain ⟨c, hc⟩ := hgap
    exact ⟨c, fun i _ => hc i.1 i.1.property⟩
  have htrace := Strip.Angular.Mark.trace_bound (Finset.univ : Finset J) W B p hW hr hrB hgap'
  let f (x : Fin (h+1) → Flat.Layer n B d) := ∏ i ∈ S, value β (M i) h x
  let f₀ (x : ZMod H.val → Flat.Layer n B d) := f (fun j => x j.val)
  let f₁ (x : ZMod H.val → Flat.Layer n B d) := f (fun j => x (-(j.val : ZMod H.val)))
  let g (y : ZMod B.val → Flat.Layer n H d) := ∏ i : J, (W i).read (y (p i)) (y (p i+1))
  have hprod (x : ZMod H.val → Flat.Layer n B d) :
      g (Flat.swapPath x) = f₀ x * star (f₁ x) := by
    unfold g
    rw [Fintype.prod_prod_type]
    calc
      _ = ∏ i : ↥S, star (value β (M i) h (fun j => x (-(j.val : ZMod H.val)))) *
          value β (M i) h (fun j => x j.val) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Fintype.prod_bool]
        exact congrArg₂ (· * ·)
          (mark_read β (M i) h hh true (hpos i i.property) (hQ (i,true)) x)
          (mark_read β (M i) h hh false (hpos i i.property) (hQ (i,false)) x)
      _ = _ := by
        rw [Finset.prod_mul_distrib]
        change (∏ i : ↥S, (starRingEnd ℂ) (value β (M i) h (fun j => x (-(j.val : ZMod H.val))))) *
          (∏ i : ↥S, value β (M i) h (fun j => x j.val)) = _
        rw [← map_prod, ← Finset.attach_eq_univ,
          Finset.prod_attach S (fun i => value β (M i) h (fun j => x (-(j.val : ZMod H.val)))),
          Finset.prod_attach S (fun i => value β (M i) h (fun j => x j.val))]
        exact mul_comm _ _
  have hsum :
      (∑ x : ZMod H.val → Flat.Layer n B d, (∏ t, Strip.Flat.layer β n B d (x t) (x (t+1))) *
        (f₀ x * star (f₁ x))) =
      ∑ y : ZMod B.val → Flat.Layer n H d, (∏ c, Strip.Flat.layer β n H d (y c) (y (c+1))) * g y := by
    refine Fintype.sum_equiv Flat.swapPath _ _ fun x => ?_
    exact congrArg₂ (· * ·) (swapPath_weight β x) (hprod x).symm
  have : NeZero (2*h) := ⟨(Nat.mul_pos (by decide) hh).ne'⟩
  have hnorm : ‖Chess.openPath (Strip.Flat.layer β n B d) h f‖^2 ≤
      ‖∑ x : ZMod H.val → Flat.Layer n B d, (∏ t, Strip.Flat.layer β n B d (x t) (x (t+1))) *
        (f₀ x * star (f₁ x))‖ :=
    Chess.norm_openPath_reflect _ (Strip.Flat.layer_pos β n B d).isHermitian h f
  rw [hsum] at hnorm
  let k : ℕ+ := ⟨r, hr⟩
  have hheat := hPrice.flat k H d le_rfl (hrB.trans hBN) hhR hhN hd hdN
  have hK := hPrice.norm_flat hr H d hhR hhN hd hdN
  have hresult : ‖Chess.openPath (Strip.Flat.layer β n B d) h f‖^2 ≤
      Real.exp (B.val * (H.val * (d.val * a))) := by
    refine (hnorm.trans htrace).trans ?_
    change ‖Strip.Flat.layer β n H d‖^(B.val-r) * (Strip.Flat.layer β n H d ^ k.val).trace.re ≤ _
    rw [Strip.Flat.trace_re β n k H d]
    calc
      _ ≤ Real.exp (H.val * (d.val * a))^(B.val-r) *
          Real.exp (k.val * (H.val * (d.val * a))) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hK _) hheat (Strip.Flat.Z_pos β n k H d).le (by positivity)
      _ = _ := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add, ← add_mul, ← Nat.cast_add]
        congr 2
        exact congrArg (fun k : ℕ => (k:ℝ)) (Nat.sub_add_cancel hrB)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le (by decide : (2:ℕ) ≠ 0)).mp ?_
  rw [← Real.exp_natCast_mul]
  refine hresult.trans_eq (congrArg Real.exp ?_)
  change (B.val:ℝ)*((↑(2*h):ℝ)*((d.val:ℝ)*a)) = (2:ℝ)*(h*(B.val*(d.val*a)))
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate.Transverse
end
