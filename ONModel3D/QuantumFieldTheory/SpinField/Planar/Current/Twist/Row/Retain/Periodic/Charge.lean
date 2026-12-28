module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Periodic.Four
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Deletion.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak.State

/-! Translate local labels and insert an entire free cube in the
critical periodic graph. The comparison below needs full strength
only on the embedded cube, even for a signed list of charges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Periodic

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open PhaseDiagram.Threshold (Side Cube project)
open NonGaussian Bridge Bridge.Arm
open NonGaussian.Threshold (betaChi_pos)
open Relative.Weak (State)
open Dipole (corr)
open Region (place)
open Bridge.Chain.Signed (environment)
open scoped Topology

abbrev law := XY.freeState betaChi

variable {P : Side} {m : ℕ} {o : Cube P} {q : Cube P → ℝ} {δ : ℝ}

theorem translate (z : Site) (p : XY.Charge Site) :
    corr law (relabel (fun x => -z+x) p) = corr law p := by
  have hc : Continuous (fun σ : SpinConfiguration 2 => XY.re (p (fun x => XY.point (σ x)))) :=
    XY.continuous_re.comp ((map_continuous p).comp
      (continuous_pi fun x => XY.point.continuous.comp (continuous_apply x)))
  have h := integral_translate (-z) law hc
  rw [(translationInvariant_iff _).mp (XY.freeState_stationary betaChi_pos.le) _] at h
  exact h.symm

theorem place_shift (o : Cube P) (z x : Site) :
    place (place o z) (-z+x) = place o x := by
  rw [← Region.place_add,add_comm (-z),add_assoc,neg_add_cancel,add_zero]

theorem recenter (o : Cube P) (z : Site) (q : Cube P → ℝ) (p : XY.Charge Site) :
    (State.ofGraph (Region.graph P) q (place (place o z))).read
        (relabel (fun x => -z+x) p) =
      (State.ofGraph (Region.graph P) q (place o)).read p := by
  apply congrArg (XY.fourier (Region.graph P).charge ((Region.graph P).weaken q))
  apply DFunLike.ext
  intro ω
  simp only [relabel_apply,Function.comp_def,place_shift]

/-- Every finite free reading survives in the intact cube. The
charge is tested at its actual translated sites on the torus. -/
theorem embed (hm : 2*m < P.val) (hq : Row.Fresh (ball m o) q)
    (p : XY.Charge ↥(box m)) :
    let g := freeGraph betaChi_pos.le (box m)
    XY.fourier g.charge g.coupling p ≤
      XY.fourier (Region.graph P).charge ((Region.graph P).weaken q)
        (relabel (Region.vertex hm o) p) := by
  intro g
  let ι := Region.vertex hm o
  let κ := Region.bond hm o
  have hl (e) : (Region.graph P).left (κ e) = ι (g.left e) := rfl
  have hr (e) : (Region.graph P).right (κ e) = ι (g.right e) := by
    change place o e.val.1 + project P (Pi.single e.val.2 1) =
      place o (e.val.1 + Pi.single e.val.2 1)
    rw [place,place,map_add,add_right_comm]
  have hu (x : ↥(box m)) : q (ι x) = 1 := hq.2.2 _ (Region.place_mem hm o x.property)
  have hw (e) : g.coupling e ≤ (environment (Region.graph P) q).coupling (κ e) := by
    change g.coupling e ≤ (Region.graph P).weaken q (κ e)
    rw [Bridge.Graph.weaken,hl,hr,hu,hu,Real.sqrt_one,mul_one,mul_one]
    exact le_rfl
  exact Label.Diagonal.Torus.embed_charge g (environment (Region.graph P) q) ι κ hl hr hw p _
    (fun _ => rfl)

theorem charge_lower {p : XY.Charge Site} (hp : LocalCharge p) (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ P : Side, 2*m < P.val → ∀ o : Cube P, ∀ q : Cube P → ℝ,
      Row.Fresh (ball m o) q →
      corr law p ≤ (State.ofGraph (Region.graph P) q (place o)).read p + δ := by
  have hb : Tendsto box atTop atTop := tendsto_atTop.mpr eventually_subset_box
  have ht := ((tendsto_readCharge betaChi_pos.le p).comp hb).eventually_const_lt
    (sub_lt_self _ hd)
  filter_upwards [hb.eventually hp, hb.eventually (hp.finite betaChi_pos.le),ht,
    eventually_subset_box ({0} : Finset Site)] with m h h' hm h₀ P hP o q hq
  have ho := h₀ (Finset.mem_singleton_self 0)
  have hw := embed hP hq (relabel (retract ho) p)
  have he : relabel (Region.vertex hP o) (relabel (retract ho) p) = relabel (place o) p := by
    apply DFunLike.ext
    intro z
    exact h _ _ (fun i hi => congrArg (fun j => z (place o j)) (retract_val ho hi))
  dsimp only at hw
  rw [h' ho,he] at hw
  exact sub_le_iff_le_add.mp (hm.le.trans hw)

theorem full_lower {p : XY.Charge Site} (hp : LocalCharge p) (hd : 0 < δ) :
    ∀ᶠ P : Side in atTop, ∀ o : Cube P,
      corr law p ≤ (State.ofGraph (Region.graph P) 1 (place o)).read p + δ := by
  obtain ⟨m,hm⟩ := (charge_lower hp hd).exists
  filter_upwards [Susceptibility.Kernel.tendsto_side.eventually (eventually_gt_atTop (2*m))]
    with P hP o
  exact hm P hP o 1 ⟨zero_le_one,le_rfl,fun _ _ => rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Periodic
end
