module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Terminal.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Order

/-! The controlled response is constructed on every centered arc from
the scalar observations at the base point. To recover the transverse
equations one needs convergent representatives only on stationary arcs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Terminal

open PowerSeries Selection.Valuation
open UniqueCFT.Rigidity.Approx (convergent)

variable {ι α : Type}

def constantPath (a : Arc ι) : Surface ι :=
  { C.comp a.toRingHom with
    commutes' := fun c => by
      change C (a (algebraMap ℂ (MvPowerSeries ι ℂ) c)) = _
      rw [a.commutes,PowerSeries.algebraMap_apply (A := Series)] }

variable [Fintype ι] (T : Observation ι α) {F : ι → MvPowerSeries ι ℂ}

def Observation.lift (a : Arc ι) (z : α) : Series :=
  constantCoeff (T.series (constantPath a) terminalRatio z)

theorem Observation.controlled (a : Arc ι) : T.Controlled a (T.lift a) :=
  T.base _ _ (fun _ => constantCoeff_C _)

def Observation.response : Response ι := fun a i => T.lift a (T.row i)

/-- Every scalar observation on a stationary arc is read by one
convergent germ, uniformly over all such arcs. -/
def Observation.AnalyticTrace (F : ι → MvPowerSeries ι ℂ) : Prop :=
  ∀ z, ∃ p : convergent ι, ∀ a : Arc ι, IsLocalHom a → (∀ i, a (F i) = 0) →
    T.lift a z = a (inclusion ι p)

theorem Observation.endpoint (hr : Reads F T.response) (ht : T.AnalyticTrace F) (n : ℕ) :
    ∃ L : ι → Fin n → AnalyticDirection ι n, Endpoint F T.response L := by
  choose g hg using ht
  refine ⟨fun i j => T.polynomial g n (j.val+1) (T.row i),?_⟩
  apply Endpoint.of_system T.system hr
  · exact T.restricts fun a _ => ⟨_,T.controlled a,fun _ => rfl⟩
  intro a ha hf v _ A hA hd i j
  have hb (z : α) : constantCoeff (T.series A terminalRatio z) = a (inclusion ι (g z)) :=
    (congrFun ((T.base A a hA).unique (T.controlled a)) z).trans (hg z a ha hf)
  exact T.evaluate g a v hb (T.transverse A v hd) (T.row i) (j.val+1)

theorem Observation.probe {g : Set (convergent ι)} (h : MarkerAlong F T.response)
    (hf : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hz : ∀ i, T.seed (T.row i) = 0) (hg : Reduced F g) (ht : T.AnalyticTrace F) :
    AnalyticProbe F := by
  have hr := h.reads hf fun a _ i => ((T.controlled a).1 (T.row i)).trans (hz i)
  exact hr.probe hg (T.endpoint hr ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Terminal
end
