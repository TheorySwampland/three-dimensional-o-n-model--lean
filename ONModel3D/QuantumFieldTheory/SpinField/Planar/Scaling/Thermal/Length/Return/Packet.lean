module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Descent.Table

/-! The packet bounds hold along every chosen dyadic tail. The real
coefficient and the complex table thus converge at the same stage,
including when several legs of one sign coincide. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Collision Filter QFTInfra.Foundation
open FirstZero.Return (Tail)
open FirstZero.Orbit (stage stage_le fine cluster_le)
open Cloud (Stage Packet points packet_points)
open Replica.Free (Dose)
open scoped Topology

variable {ν : Path} {z : UnitFn} {X Y : List (Point 2)} {P N : Stage → List Dose}

theorem Active.table_real {ν : State} (hν : Active ν) (z : UnitFn) (n : ℕ)
    {P N : List Dose} (hp : Cloud.Pos P) (hn : Cloud.Pos N) :
    Cloud.table ν z n P N = ((Cloud.table ν z n P N).re : ℂ) := by
  simp only [Cloud.table,Stable.scaled,Complex.re_ofReal_mul]
  rw [Complex.ofReal_mul _ (Cloud.lattice ν P N).re,← (Active.lattice_sign hν hp hn).1]

theorem SeparatedBound.value_bound_on {U : Tail} {L : Filter Stage}
    (h : SeparatedBound ν z U) (hp : Packet L P X) (hn : Packet L N Y)
    (hl : L ≤ fine U) (hd : X.Disjoint Y) :
    ∃ C : ℝ, ∀ᶠ a in L, |Cloud.value (ν a.2) z P N a| ≤ C := by
  obtain ⟨ρ,hρ,hs⟩ := hp.gap hn hd
  obtain ⟨M,_,hsite⟩ := site_dist_bound_on h hρ
  have hmesh : Tendsto Prod.snd L (U.val : Filter ℕ) :=
    (tendsto_snd.mono_left curry_le_prod).mono_left hl
  refine ⟨(X.length.factorial : ℝ) * M^X.length,?_⟩
  filter_upwards [hp.length,hp.prob,hn.prob,hs,hmesh.eventually hsite]
    with a hk ha hb hd' he
  rw [Cloud.value,Cloud.table_sample]
  refine Cloud.abs_sample_le_of_forall ha fun p hP =>
    Cloud.abs_sample_le_of_forall hb fun q hN => ?_
  rw [abs_of_nonneg (Active.site_nonneg (h.free a.2) z _ _ _),← hk,← hP.length_eq]
  refine he p q fun i hi j hj => ?_
  obtain ⟨w,hw,hi'⟩ := hP.mem hi
  obtain ⟨v,hv,hj'⟩ := hN.mem hj
  exact hd' w hw v hv i hi' j hj'

theorem tendsto_coeff_on {U : Tail} (hP : Packet (stage U : Filter Stage) P X)
    (hN : Packet (stage U : Filter Stage) N Y) (h : SeparatedBound ν z U) (hd : X.Disjoint Y) :
    Tendsto (fun a : Stage => Cloud.value (ν a.2) z P N a) (stage U : Filter Stage) (𝓝 (coeff U ν z P N)) := by
  apply Cloud.tendsto_limUnder_of_bounded
  simpa only [Real.norm_eq_abs] using h.value_bound_on hP hN (stage_le U) hd

theorem tendsto_table_on {U : Tail} (hP : Packet (stage U : Filter Stage) P X)
    (hN : Packet (stage U : Filter Stage) N Y) (h : SeparatedBound ν z U) (hd : X.Disjoint Y) :
    Tendsto (fun a : Stage => Cloud.table (ν a.2) z a.2 (P a) (N a)) (stage U : Filter Stage)
      (𝓝 (coeff U ν z P N : ℂ)) := by
  refine (tendsto_coeff_on hP hN h hd).ofReal.congr' ?_
  filter_upwards [hP.prob,hN.prob] with a hp hn
  exact (Active.table_real (h.free a.2) z a.2 hp.pos hn.pos).symm

theorem tendsto_joint_on (U : Tail) (h : SeparatedBound ν z U)
    (hd : X.Disjoint Y) :
    Tendsto (fun a : Stage => Cloud.value (ν a.2) z (points X) (points Y) a) (stage U : Filter Stage)
      (𝓝 (joint U ν z X Y)) :=
  tendsto_coeff_on ((packet_points X).mono (cluster_le U)) ((packet_points Y).mono (cluster_le U))
    h hd

theorem joint_comm_on (U : Tail) (h : SeparatedBound ν z U)
    (hd : X.Disjoint Y) : joint U ν z X Y = joint U ν z Y X :=
  tendsto_nhds_unique_of_eventuallyEq (tendsto_joint_on U h hd) (tendsto_joint_on U h hd.symm)
    (Eventually.of_forall fun a => Cloud.table_comm_re (ν a.2) z a.2 _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
