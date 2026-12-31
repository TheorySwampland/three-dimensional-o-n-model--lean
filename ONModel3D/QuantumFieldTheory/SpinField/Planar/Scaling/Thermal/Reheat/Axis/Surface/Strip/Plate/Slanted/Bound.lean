module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate.Horizontal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate.Transverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Slanted.Bound
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Slanted.Bound

/-! # Transfer norm bounds for the unfolded slanted strips -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate.Slanted

open Equator.Loop.Time
open Light.Slab
open Light.Slab.Plate (Slanted wide Transverse Horizontal)
open Light.Slab.Plate.Slanted (Fits horizontal forwardCut forward_address backward_inside
  backward_address backward_cut_info backward_avoid)
open scoped Classical Matrix.Norms.L2Operator

variable (β : Length.Band) {n h R : ℕ} {b : ℕ+} {I : Type*} {S : Finset I} {F : I → Slanted n}

/-- Read an ordinary transfer cut near the center of the short segment. -/
def forward (E : Slanted n) (T : ℕ+) (h R k : ℕ) {b : ℕ+}
    (x : Fin (6*R+1) → Flat.Layer n (wide T) b) : ℂ :=
  let q := (E.forwardPose T h R k).reduce (wide T) b
  let u := x (Angular.cellIndex (6*R) (E.forwardCut R)) ∘ q
  let v := x (Angular.cellIndex (6*R) (E.forwardCut R+1)) ∘ q
  if E.rev then read β E.probe v u else read β E.probe u v

/-- Read a conjugated transverse cut in the reflected long segment. -/
def backward (E : Slanted n) (T : ℕ+) (h R k : ℕ) {b : ℕ+}
    (x : Fin (h-8*R+1) → Flat.Layer n (wide T) b) : ℂ :=
  Transverse.value β
    ⟨E.probe.conjugate, E.backwardPose h R, E.backwardCut T h R k, !E.rev⟩ (h-8*R) x

private theorem horizontal_value (E : Slanted n) (T : ℕ+) (h R k : ℕ)
    (hr : 2 ≤ R) (hl : |E.lag| ≤ 2*(R:ℤ)) (x : Fin (6*R+1) → Flat.Layer n (wide T) b) :
    forward β E T h R k x = Horizontal.value β (horizontal E T h R k hr hl) x := by
  let M := horizontal E T h R k hr hl
  have hlag := abs_le.mp hl
  have hc : 0 ≤ E.forwardCut R ∧ E.forwardCut R < (6*R:ℕ) := by unfold forwardCut; omega
  have h₀ : Angular.cellIndex (6*R) (E.forwardCut R) = M.cut.castSucc :=
    Fin.ext (Angular.cellIndex_val (by omega))
  have h₁ : Angular.cellIndex (6*R) (E.forwardCut R+1) = M.cut.succ := by
    apply Fin.ext
    rw [Angular.cellIndex_val (by omega)]
    change (E.forwardCut R+1).toNat = (E.forwardCut R).toNat+1
    omega
  rw [forward, h₀, h₁]
  rfl

/-- In the forward strip all probes are ordinary marks on separate local supports. -/
theorem Fits.forward_bound (hfit : Fits S F b h R) (T : ℕ+) (hr : 2 ≤ R)
    (_hh : 32*R ≤ h) (hT : 2*h ≤ T.val) (k : ℕ) {r N : ℕ} {a : ℝ}
    (hr₀ : 0 < r) (hrR : r ≤ R) (price : Strip.Band.Price β n r N a)
    (hb : r ≤ b.val) (hbN : b.val ≤ N) (hwideN : 2*T.val ≤ N) :
    ‖Chess.openPath (Strip.Flat.layer β n (wide T) b) (6*R) (fun x => ∏ i ∈ S, forward β (F i) T h R k x)‖ ≤
      Real.exp ((6*R:ℕ)*((wide T).val*(b.val*a))) := by
  let M (i : ↥S) := horizontal (F i) T h R k hr (hfit.lag i i.property)
  have hreg (i : ↥S) : Set.InjOn ((M i).pose.reduce (wide T) b) ↑(M i).probe.region := by
    intro z hz z' hz' he
    exact hfit.injective i i.property hz hz'
      (forward_address hT (hfit.inside i i.property z hz) (hfit.inside i i.property z' hz') rfl he).2
  have hsep (i j : ↥S) (hij : i ≠ j) (hc : (M i).cut = (M j).cut) :
      Disjoint ((M i).probe.region.image ((M i).pose.reduce (wide T) b))
        ((M j).probe.region.image ((M j).pose.reduce (wide T) b)) := by
    have hc' : ((F i).forwardCut R).toNat = ((F j).forwardCut R).toNat := congrArg Fin.val hc
    have hli := abs_le.mp (hfit.lag i i.property)
    have hlj := abs_le.mp (hfit.lag j j.property)
    have hlag : (F i).lag = (F j).lag := by unfold forwardCut at hc'; omega
    refine Finset.disjoint_left.mpr fun t ht ht' => ?_
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨z', hz', he⟩ := Finset.mem_image.mp ht'
    have ⟨hlate, haddr⟩ :=
      forward_address hT (hfit.inside i i.property z hz) (hfit.inside j j.property z' hz') hlag he.symm
    exact Finset.disjoint_left.mp
      (hfit.apart i i.property j j.property (fun he => hij (Subtype.ext he)) hlate hlag)
      (Finset.mem_image_of_mem _ hz) (Finset.mem_image.mpr ⟨z', hz', haddr.symm⟩)
  have hv : (fun x : Fin (6*R+1) → Flat.Layer n (wide T) b => ∏ i ∈ S, forward β (F i) T h R k x) =
      fun x => ∏ i : ↥S, Horizontal.value β (M i) x := by
    funext x
    rw [← Finset.attach_eq_univ, ← Finset.prod_attach S (fun i => forward β (F i) T h R k x)]
    exact Finset.prod_congr rfl (fun i _ => horizontal_value β _ T h R k hr (hfit.lag i i.property) x)
  rw [hv]
  refine (Strip.Plate.Horizontal.open_bound β Finset.univ M (fun i _ => hreg i) (fun i _ j _ => hsep i j)).trans ?_
  have hwide : r ≤ (wide T).val := by change r ≤ 2*T.val; omega
  have hn := price.norm_flat hr₀ (wide T) b hwide hwideN hb hbN
  exact (pow_le_pow_left₀ (norm_nonneg _) hn _).trans_eq (by rw [← Real.exp_natCast_mul])

/-- In the backward strip reflection leaves a common transverse interval
of length at least the reference width. -/
theorem Fits.backward_bound (hfit : Fits S F b h R) (T : ℕ+) (hr : 2 ≤ R)
    (hh : 32*R ≤ h) (hT : 2*h ≤ T.val) (k : ℕ) {r N : ℕ} {a : ℝ}
    (hr₀ : 0 < r) (hrR : r ≤ R) (price : Strip.Band.Price β n r N a)
    (hb : r ≤ b.val) (hbN : b.val ≤ N) (hwideN : 2*T.val ≤ N) :
    ‖Chess.openPath (Strip.Flat.layer β n (wide T) b) (h-8*R) (fun x => ∏ i ∈ S, backward β (F i) T h R k x)‖ ≤
      Real.exp ((h-8*R:ℕ)*((wide T).val*(b.val*a))) := by
  let W := h-8*R
  have hW : 0 < W := by dsimp [W]; omega
  let M (i : I) : Transverse n (wide T) :=
    ⟨(F i).probe.conjugate, (F i).backwardPose h R, (F i).backwardCut T h R k, !(F i).rev⟩
  have hp (i : I) (hi : i ∈ S) (z) (hz : z ∈ (M i).probe.region) :
      2 ≤ (M i).pose.atSite z 0 ∧ (M i).pose.atSite z 0 ≤ (W:ℤ)-2 :=
    backward_inside hr hh (hfit.inside i hi z hz) (hfit.lag i hi)
  have hreg (i : I) (hi : i ∈ S) :
      Set.InjOn ((M i).pose.reduce (Transverse.height W hW) b) ↑(M i).probe.region := by
    intro z hz z' hz' he
    exact hfit.injective i hi hz hz' (backward_address hW (hp i hi z hz) (hp i hi z' hz') rfl he)
  have hsep (i : I) (hi : i ∈ S) (j : I) (hj : j ∈ S) (hij : i ≠ j) (hc : (M i).cut = (M j).cut) :
      Disjoint ((M i).probe.region.image ((M i).pose.reduce (Transverse.height W hW) b))
        ((M j).probe.region.image ((M j).pose.reduce (Transverse.height W hW) b)) := by
    have ⟨hlate, hlag⟩ := backward_cut_info hr hh hT (hfit.lag i hi) (hfit.lag j hj) hc
    refine Finset.disjoint_left.mpr fun t ht ht' => ?_
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨z', hz', he⟩ := Finset.mem_image.mp ht'
    have haddr := backward_address hW (hp i hi z hz) (hp j hj z' hz') hlag he.symm
    exact Finset.disjoint_left.mp (hfit.apart i hi j hj hij hlate hlag)
      (Finset.mem_image_of_mem _ hz) (Finset.mem_image.mpr ⟨z', hz', haddr.symm⟩)
  have hgap : ∃ c : ZMod (wide T).val, ∀ i ∈ S, ∀ t : ℕ, t < r → (M i).cut ≠ c+t :=
    ⟨((((2*(k:ℤ)+1)*h + 8*R:ℤ)) : ZMod (wide T).val),
      fun i hi t ht => backward_avoid hr hh hT (hfit.lag i hi) (ht.trans_le hrR)⟩
  have hwide : r ≤ (wide T).val := by change r ≤ 2*T.val; omega
  have hWmin : r ≤ 2*W := by dsimp [W]; omega
  have hWmax : 2*W ≤ N := by dsimp [W]; omega
  exact Strip.Plate.Transverse.open_bound S M W hW hp hsep hreg hr₀ hwide hgap price hwideN hb hbN hWmin hWmax

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate.Slanted
end
