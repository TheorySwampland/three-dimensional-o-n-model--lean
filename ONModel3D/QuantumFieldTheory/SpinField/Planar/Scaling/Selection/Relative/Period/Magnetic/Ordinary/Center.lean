module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Ordinary.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Ordinary.Mixed

/-! Pass from normalized windows to central radial states one slot
at a time. The other windows remain fixed in each limit, so only
their individual finite moments enter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary

open Critical QFTInfra.Foundation Stress Finset
open Filter MeasureTheory Metric
open Equator.Rigid (normalizedKernel normalizedLaw)
open Letter.Packet.Field Letter.Packet.Field.Plane
open Stress.Fusion.Odd
open Speed.Depth.Radial.Magnetic.Spin (leg)
open Selection.Return.Local.Response (fieldIntegral UniformMoment chamber_remote field_record field_pair)
open Vertex (unit chart)
open scoped Topology RealInnerProductSpace Classical

variable {Q : FieldLaw 2} {Δ δ ε : ℝ} (w : Radial.System Q Δ) (h : Vertex.Joint Q) {q : ℕ}

local notation "K" => normalizedKernel Q
local notation "μ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)
local notation "Y" => Magnet.state (normalizedKernel Q) Δ

theorem center (hd : Δ ≤ 3) (k : Fin q → Fin 2) {x : Config 2 q} (hx : Function.Injective x)
    (hfar : ∀ i j, i ≠ j → (2:ℝ) ≤ radius (x i-x j)) :
    moment w h (fun _ => Δ) (fun i => Y (k i)) x unit = K q k x := by
  let V (i : Fin q) := chart w h (x i) unit (Y (k i))
  suffices εbound : ∀ ε : ℝ, 0 < ε → dist (fieldIntegral V) (K q k x) ≤ ε by
    have he : fieldIntegral V = K q k x := dist_le_zero.mp (le_of_forall_pos_le_add
      (fun ε hε => by simpa only [zero_add] using εbound ε hε))
    simpa only [moment,insertion,V,unit,Real.one_rpow,inv_one,one_smul] using he
  intro ε hε
  obtain ⟨δ,hδ,hb⟩ := average w k hx hε
  let U (f : Fin q → RealTest) (i : Fin q) := leg w (k i) (f i)
  let Good (j : Fin q) (f : RealTest) := Localized (x j) δ f ∧
    leg w (k j) f ∈ Radial.interior Q (x j) unit
  have step (J : Finset (Fin q)) : ∀ f : Fin q → RealTest, (∀ j, Good j (f j)) →
      dist (fieldIntegral (J.piecewise V (U f))) (K q k x) ≤ ε := by
    induction J using Finset.induction_on with
    | empty =>
      simp only [piecewise_empty]
      exact fun f hf => hb f (fun j => (hf j).1)
    | @insert i J hi ih =>
      intro f hf
      let W := (insert i J).piecewise V (U f)
      have hw (j) : W j = V j ∨ W j = U f j := by
        by_cases hj : j ∈ insert i J
        · exact .inl (piecewise_eq_of_mem _ _ _ hj)
        exact .inr (piecewise_eq_of_notMem _ _ _ hj)
      have hm (j) : UniformMoment Q (fun _ => ⇑(W j)) := by
        rcases hw j with hj|hj
        · rw [hj]
          intro p hp
          refine ⟨lpNorm (V j) p μ,fun _ => ⟨?_,le_rfl⟩⟩
          have hh := insertion_moment w h (w.geometry.eigen (k j)) hd hp (x j) unit
          simpa only [insertion,V,unit,Real.one_rpow,inv_one,one_smul] using hh
        rw [hj]
        exact leg_moment w (k j) (f j)
      obtain ⟨C,Z,hZ⟩ := (UniformMoment.product (univ.erase i)
        (fun j _ => ⇑(W j)) (fun j _ => hm j)).ambient
      let z := Z 0
      have hz : ⇑z =ᵐ[μ] fun ω => ∏ j ∈ univ.erase i, W j ω := (hZ 0).1
      have hremote : z ∈ Radial.exterior w (x i) unit := by
        refine (remote_mem w _ _ _).mpr (field_record W (fun j hj => ?_) hz)
        have hgap : unit.val + unit.val ≤ radius (x i-x j) := by
          simpa only [unit,one_add_one_eq_two] using hfar i j (mem_erase.mp hj).1.symm
        refine (remote_mem w _ _ _).mp (chamber_remote w hgap ?_)
        rcases hw j with hj|hj
        · rw [hj]
          exact Vertex.chart_inside w _ _ h _
        rw [hj]
        exact (hf j).2
      change dist (fieldIntegral W) _ ≤ _
      rw [field_pair W i z hz,show W i = V i from piecewise_insert_self ..]
      let L := Radial.outward w (x i) unit ⟨z,hremote⟩
      erw [show V i = chart w h (x i) unit (Y (k i)) from rfl,
        Vertex.chart_outer w (x i) unit h _ ⟨z,hremote⟩]
      let S := {u : Uniqueness.Rank.Radial.Wall.Read.space Q Δ | dist ⟪u,L⟫ (K q k x) ≤ ε}
      have hc : IsClosed S := isClosed_le
        ((continuous_id.inner (𝕜 := ℝ) continuous_const).dist continuous_const) continuous_const
      change Y (k i) ∈ S
      rw [← hc.closure_eq]
      refine Metric.mem_closure_iff.mpr fun η hη => ?_
      obtain ⟨g,hg,F,hF,he⟩ := approximate_leg w (x i) (k i) hδ hη
      refine ⟨Radial.inward w (x i) unit F,?_,(dist_comm _ _).trans_lt he⟩
      let f' := Function.update f i g
      let T := J.piecewise V (U f')
      have hf' (j) : Good j (f' j) := by
        by_cases hj : j = i
        · subst j
          rw [show f' i = g from Function.update_self ..]
          exact ⟨hg,hF ▸ F.property⟩
        rw [show f' j = f j from Function.update_of_ne hj ..]
        exact hf j
      have ht : ⇑z =ᵐ[μ] fun ω => ∏ j ∈ univ.erase i, T j ω := by
        refine hz.trans (.of_forall fun ω => prod_congr rfl fun j hj => ?_)
        have hji := (mem_erase.mp hj).1
        rw [show W j = J.piecewise V (U f) j from piecewise_insert_of_ne J V (U f) hji]
        by_cases hmem : j ∈ J
        · rw [piecewise_eq_of_mem _ _ _ hmem,show T j = V j from piecewise_eq_of_mem _ _ _ hmem]
        rw [piecewise_eq_of_notMem _ _ _ hmem,show T j = U f' j from piecewise_eq_of_notMem _ _ _ hmem]
        simp only [U,f',Function.update_of_ne hji]
      have hh := ih f' hf'
      have hfi : T i = F.val := by
        rw [show T i = U f' i from piecewise_eq_of_notMem _ _ _ hi,hF]
        simp only [U,f',Function.update_self]
      change dist (fieldIntegral T) _ ≤ _ at hh
      erw [field_pair T i z ht,hfi,Radial.pairing w (x i) unit F ⟨z,hremote⟩] at hh
      exact hh
  have hex (i) : ∃ f, Good i f := by
    obtain ⟨g,hg,F,hF,_⟩ := approximate_leg w (x i) (k i) hδ one_pos
    exact ⟨g,hg,hF ▸ F.property⟩
  choose f hf using hex
  simpa only [piecewise_univ] using step univ f hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary
end
