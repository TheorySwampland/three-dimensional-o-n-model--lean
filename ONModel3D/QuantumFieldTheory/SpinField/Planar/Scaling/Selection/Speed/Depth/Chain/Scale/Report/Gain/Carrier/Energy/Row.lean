module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Moment.Cylinder

/-! Absolute summability of translated layers in the moving law.
The exponential layer budget is charged before summing the translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Filter MeasureTheory NonGaussian Reference
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open Meet.Restart
open Real (exp)
open scoped Classical Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {k m n : ℕ} {d D : ℝ}
    {f : ∀ r, Word A r → ℝ}

def layer_size (p : Letters A) (k : ℕ) (f : ∀ r, Word A r → ℝ) (r : ℕ) :=
  lpNorm ((Hilbert.tests p).expand (box r) (f r)) k p.toMeasure

structure Decays (p : Letters A) (k : ℕ) (d D : ℝ) (f : ∀ r, Word A r → ℝ) : Prop where
  summable : Summable (fun r : ℕ => exp (d*(r:ℝ)) * layer_size p k f r)
  bound : (∑' r : ℕ, exp (d*(r:ℝ)) * layer_size p k f r) ≤ D

def packet (h : Homogeneous p) (f : ∀ r, Word A r → ℝ) (r : ℕ) (U : Finset Site) :=
  ∑ u ∈ U, atom h f r u

theorem packet_bound (h : Homogeneous p) (f : ∀ r, Word A r → ℝ)
    (hk : 1 ≤ k) (r : ℕ) (U : Finset Site) :
    MemLp (packet h f r U) k p.toMeasure ∧
    lpNorm (packet h f r U) k p.toMeasure ≤ U.card * layer_size p k f r := by
  have hr (u : Site) (_ : u ∈ U) := atom_memLp h f r u k
  constructor
  · have he : ⇑(packet h f r U) =ᵐ[p.toMeasure] ∑ u ∈ U, ⇑(atom h f r u) :=
      Lp.coeFn_finsetSum _ _
    exact (memLp_finsetSum' U (f := fun u => ⇑(atom h f r u)) hr).ae_eq he.symm
  · refine (Layer.finite_lp U (atom h f r) hk hr).trans_eq ?_
    simp only [atom,Layer.translate_norm,sum_const,nsmul_eq_mul,layer_size]

def touch (h : Homogeneous p) (f : ∀ r, Word A r → ℝ) (m r : ℕ) :=
  packet h f r (box (m+r))

theorem touch_summable (h : Homogeneous p) (hd : 0 < d) (hk : 2 ≤ k)
    (hf : Decays p k d D f) (m : ℕ) :
    Summable (touch h f m) := by
  have hs := sum_card_weight hd (u := layer_size p k f) (fun _ => lpNorm_nonneg) hf.summable m
  refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hs).of_norm
  intro r
  obtain ⟨hm,hb⟩ := packet_bound h f (by omega : 1 ≤ k) r (box (m+r))
  exact (Meet.Reading.Orbit.Moment.two_le hk hm).trans hb

def reserve (h : Homogeneous p) (f : ∀ r, Word A r → ℝ) (m n : ℕ) :=
  ∑' j : ℕ, touch h f m (j + (n/16+1))

theorem layer_budget (hd : 0 < d) :
    ∃ C > (0:ℝ), ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {p : Letters A} (h : Homogeneous p) {k m n : ℕ} {D : ℝ} {f : ∀ r, Word A r → ℝ},
      2 ≤ k → 0 < D → Decays p k d D f → m ≤ n →
      lpNorm (∑ r ∈ range (n/16+1), packet h f r (box (3*n/4)) : Hilbert p) k p.toMeasure ≤
        8*D*(1+(n:ℝ))^3 ∧
      MemLp (reserve h f m n) k p.toMeasure ∧
      lpNorm (reserve h f m n) k p.toMeasure ≤ C*D*exp (-(d/32*(n:ℝ))) := by
  obtain ⟨C,hC,ht⟩ := tail_bound hd
  refine ⟨C,hC,?_⟩
  intro A _ _ _ p h k m n D f hk hD hf hm
  have hk' : 1 ≤ k := by omega
  obtain ⟨h₁,hs,h₂⟩ := ht (u := layer_size p k f) hD.le
    (fun _ => lpNorm_nonneg) hf.summable hf.bound hm
  refine ⟨?_,?_⟩
  · let U := box (3*n/4)
    refine (Layer.finite_lp _ (fun r => packet h f r U) hk'
      (fun r _ => (packet_bound h f hk' r U).1)).trans ?_
    exact (sum_le_sum fun r _ => (packet_bound h f hk' r U).2).trans h₁
  · let r := fun j : ℕ => j + (n/16+1)
    have hsum : Summable fun j : ℕ => touch h f m (r j) :=
      (summable_nat_add_iff _).mpr (touch_summable h hd hk hf m)
    have hl (j : ℕ) := packet_bound h f hk' (r j) (box (m+r j))
    have hp : Summable fun j : ℕ => lpNorm (touch h f m (r j)) k p.toMeasure :=
      Summable.of_nonneg_of_le (fun _ => lpNorm_nonneg) (fun j => (hl j).2) hs
    obtain ⟨ha,hb⟩ := Layer.series_lp hk' hsum (fun j => (hl j).1) hp
    exact ⟨ha,hb.trans ((hp.tsum_le_tsum (fun j => (hl j).2) hs).trans h₂)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
