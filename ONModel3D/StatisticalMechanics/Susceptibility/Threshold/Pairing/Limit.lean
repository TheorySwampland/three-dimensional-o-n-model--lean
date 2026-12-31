module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Fixed
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Residual
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Pairing

/-! Keep the insertion at the origin of the close pair. At each fixed
offset the lattice error tends to zero before the offset is shrunk.
The value estimate is used only in the unweighted pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing

open Direction Filter
open scoped Topology

def remainder (o : Bool) (M : Pair) (F : Triple) (x z v : Point) (r a c : ℝ) : ℝ :=
  if o then residual M (fun y u w => F u y w) x z v r a c
  else F x (x+v) z / a - c * M (x+v) z

def Cancel (o : Bool) (M : ℕ → Pair) (F : ℕ → Triple) (x z : Point)
    (v : ℕ → ℕ → Point) (r : ℕ → ℝ) (a : ℕ → ℕ → ℝ) (c : ℝ) : Prop :=
  Tendsto (fun q : ℕ × ℕ => remainder o (M q.2) (F q.2) x z (v q.1 q.2)
    (r q.1) (a q.1 q.2) c) (atTop.curry atTop) (𝓝 0)

variable {M : ℕ → Pair} {F : ℕ → Triple} {m : Pair} {f : Triple}
    {x z e : Point} {v : ℕ → ℕ → Point} {r A : ℕ → ℝ} {a : ℕ → ℕ → ℝ} {c : ℝ}

/-- The sign choice does not change the order of the two limits. -/
theorem Cancel.value (h : Cancel false M F x z v r a c) (hm : PairLimit M m)
    (hf : TripleLimit F f) (hxz : x ≠ z) (he : e ≠ 0)
    (hm' : DifferentiableAt ℝ (fun u => m u z) x)
    (hr : ∀ j, 0 < r j) (ht : Tendsto r atTop (𝓝 0))
    (ha : ∀ᶠ j in atTop, 0 < A j ∧ Tendsto (a j) atTop (𝓝 (A j)))
    (hv : ∀ᶠ j in atTop, Tendsto (v j) atTop (𝓝 (r j • e))) :
    Tendsto (fun j => f x (x + r j • e) z / A j) atTop (𝓝 (c * m x z)) := by
  have hs : Tendsto (fun j => x + r j • e) atTop (𝓝 x) := by
    simpa using (ht.smul_const e).const_add x
  have herr : Tendsto (fun j => f x (x + r j • e) z / A j - c * m (x + r j • e) z)
      atTop (𝓝 0) := by
    refine Direction.outer_zero ?_ h
    filter_upwards [hv,ha,hs.eventually_ne hxz] with j hj hA hx
    have hn : x ≠ x + r j • e := (add_ne_left.mpr (smul_ne_zero (hr j).ne' he)).symm
    have hp := (tendsto_id : Tendsto (id : ℕ → ℕ) atTop atTop) |>.prodMk
      ((hj.const_add x).prodMk_nhds (tendsto_const_nhds (x := z)))
    exact (((hf.fixed x _ z hx hn hxz).comp hp).div hA.2 hA.1.ne').sub
      (((hm _ _ hx).comp hp).const_mul c)
  have hz := (hm'.continuousAt.tendsto.comp hs).const_mul c
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using herr.add hz

private theorem transpose (hf : TripleLimit F f) :
    TripleLimit (fun i y u w => F i u y w) (fun y u w => f u y w) := by
  intro y x z hxz hyx hyz
  have hswap : Continuous (fun p : Point × Point × Point => (p.2.1,p.1,p.2.2)) := by fun_prop
  exact (hf x y z hyz hyx.symm hxz).comp
    (tendsto_fst.prodMk ((hswap.tendsto (y,x,z)).comp tendsto_snd))

theorem Cancel.slope (h : Cancel true M F x z v r a c) (hm : PairLimit M m)
    (hf : TripleLimit F f) (hxz : x ≠ z) (he : e ≠ 0)
    (hr : ∀ j, 0 < r j) (ht : Tendsto r atTop (𝓝 0))
    (hv : ∀ᶠ j in atTop, Tendsto (v j) atTop (𝓝 (r j • e))) :
    Paired m (fun y u w => f u y w) x z e r a c :=
  Paired.of_residual hm (transpose hf) hxz he hr ht tendsto_const_nhds tendsto_const_nhds hv h

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing
end
