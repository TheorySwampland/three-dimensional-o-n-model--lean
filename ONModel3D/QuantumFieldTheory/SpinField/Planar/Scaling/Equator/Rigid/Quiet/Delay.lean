module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Experiment

/-! Reassign the vacuum band to a longer mirror separation. The
lattice observer, contact term and original sites are unchanged.
The finite comparison cost may depend on the length multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet

open Critical Critical.Interaction Collision Filter NonGaussian Trace
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {e : Trace.Experiment ν}
    (hν : IsFreeBoundaryState betaChi ν) (L : ℕ)

def delayed (e : Trace.Experiment ν) : Trace.Trial :=
  ⟨e.sensor,e.contact,fun j => (e.mirror j).trace.band hν (L * (j+1))⟩

theorem heat (e : Trace.Experiment ν) (j : ℕ) :
    ((delayed hν L e).band j).heat = (e.mirror j).trace.square (L * (j+1)) :=
  (e.mirror j).trace.heat hν _

variable {w : Word}

theorem observed (hw : e.Checks S p w) :
    (delayed hν L e).Observed ν S p mesh w := by
  refine ⟨hw.1,?_⟩
  intro ε hε
  filter_upwards [hw.2 _ (half_pos hε)] with s hs
  obtain ⟨d,B,hB,hf⟩ := hs
  have ht : Tendsto (fun x => B ^ 2 * Real.exp (-x)) atTop (𝓝 0) := by
    simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (B ^ 2)
  obtain ⟨R,hR⟩ := (ht.eventually_le_const (sq_pos_of_pos (half_pos hε))).exists
  refine ⟨R * (L*d:ℕ),B * Real.exp (R * (L*d:ℕ)),?_⟩
  filter_upwards [hf] with j hj
  obtain ⟨m,k,Y,hg,hx,hy,he⟩ := hj
  have hl : L*(j+1) ≤ m*(L*d) := by rw [mul_left_comm m]; exact Nat.mul_le_mul_left L hg
  have hu := ((e.mirror j).trace.bound Y hν hl hx hy R).trans (add_le_add le_rfl hR)
  obtain ⟨v,hn,hb,hv⟩ := ((delayed hν L e).band j).approximate (R * (L*d:ℕ))
    (mul_nonneg hB (Real.exp_pos _).le) (half_pos hε) hu
  refine ⟨v,hn,hb,?_⟩
  exact (abs_sub_le _ _ _).trans ((add_le_add he hv).trans_eq (add_halves ε))

theorem tests (hw : e.Covers S p) : (delayed hν L e).Tests ν S p mesh := by
  refine ⟨observed hν L hw.1,fun n hn he l => ?_⟩
  obtain ⟨x,U,hx,hU,ht⟩ := hw.2 n hn he l
  exact ⟨x,U,hx,hU,fun f hf hd hu => observed hν L (ht f hf hd hu)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet
end
