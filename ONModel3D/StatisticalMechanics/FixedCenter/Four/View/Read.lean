module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.View.Pose
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Convert.Joint

/-! Read the planted angles at positive radii and pass to the two-radius record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.View

open Finset MeasureTheory PhaseDiagram Moderate
open LayerBridge.Capacity (exchange)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open Leaf (Side corner)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ}

open Large.Plane (place place_other)
open Four.Stream
open Four.Normal (parts)
variable (G : Graph N V E) {s : ℝ}


theorem read_parts {r : ℝ} (hr : 0 < r) (u : Circle) :
    (parts ((r:ℂ) * u)).2 = u :=
  congrArg Prod.snd (Normal.parts_polar (r,u) hr)

theorem raw_shot {p : Profile N V E} (hp : Regular G p) (θ : Table V E → Circle) :
    raw G (G.shot p θ) = θ := by
  funext ⟨l,i⟩
  rcases i with i | e | i
  · rw [raw,Graph.shot]
    simp only [Film.A_pose]
    exact read_parts (hp.2 _ _) _
  · exact read_parts (hp.1.1 _) _
  · rw [raw,Graph.shot]
    dsimp only
    rw [read_parts (hp.1.1 _),read_parts (hp.1.2 _),mul_div_cancel]

theorem measurable_raw [Fintype V] : Measurable (raw G) := by
  refine measurable_pi_iff.mpr fun ⟨l,i⟩ => ?_
  rcases i with i | e | i
  · exact Normal.measurable_parts.snd.comp ((G.continuous_A i l).measurable.comp
      measurable_fst.fst)
  · exact Normal.measurable_parts.snd.comp ((measurable_pi_apply _).comp measurable_fst.snd)
  · exact (Normal.measurable_parts.snd.comp ((measurable_pi_apply _).comp measurable_fst.snd)).mul
      (Normal.measurable_parts.snd.comp ((measurable_pi_apply _).comp measurable_snd))

theorem measurable_phase [Fintype V] [Fintype E] (s : ℝ) : Measurable (phase G s) :=
  (measurable_raw G).comp (Convert.continuous_scatter G s).measurable

theorem continuous_clear : Continuous (clear G) := by
  have c (a b : Fin N) (hab : a ≠ b) : Continuous (fun σ : V → Spin N => place hab σ 1) := by
    exact (Large.Plane.continuous_place (I := V) hab).comp
      (f := fun σ : V → Spin N => (σ,(1 : V → Circle))) (continuous_id.prodMk continuous_const)
  have hp : Continuous fun σ : V → Spin N => G.pose σ 1 :=
    (c _ _ G.axes.cd).comp (c _ _ G.axes.ab)
  exact ((hp.comp continuous_fst.fst).prodMk continuous_fst.snd).prodMk continuous_snd

theorem continuous_record (s : ℝ) : Continuous (record G s) :=
  (continuous_clear G).comp
    (f := Graph.visible ∘ G.scatter s)
    ((by unfold Graph.visible; fun_prop : Continuous (Graph.visible (N:=N) (V:=V) (E:=E))).comp
      (Convert.continuous_scatter G s))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.View
end
