module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Dynamics

/-! # The vacuum sector of a family of compressed local readings -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Sector

open Ultra Filter Complex Set
open scoped Topology

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  (D : Flow E) (V : Ultrafilter ι) (Ω : D.regular V) (S : Set (operators E))

/-- The vacuum and every word obtained by local actions, their adjoints
and real time translations generate the smallest closed invariant space. -/
def sector : Submodule ℂ (D.regular V) :=
  sInf {K : Submodule ℂ (D.regular V) |
    IsClosed (K : Set (D.regular V)) ∧ Ω ∈ K ∧
    (∀ u : ℝ, ∀ x ∈ K, D.dynamics V (u:ℂ) x ∈ K) ∧
    (∀ X ∈ S, ∀ x ∈ K, D.compress V X x ∈ K) ∧
    (∀ X ∈ S, ∀ x ∈ K, star (D.compress V X) x ∈ K)}

theorem closed : IsClosed (sector D V Ω S : Set (D.regular V)) := by
  rw [sector,Submodule.coe_sInf]
  exact isClosed_iInter fun K => isClosed_iInter fun hK => hK.1

instance complete : CompleteSpace (sector D V Ω S) :=
  (closed D V Ω S).completeSpace_coe

theorem vacuum_mem : Ω ∈ sector D V Ω S :=
  Submodule.mem_sInf.mpr fun _ hK => hK.2.1

theorem time_mem (u : ℝ) {x : D.regular V} (hx : x ∈ sector D V Ω S) :
    D.dynamics V (u:ℂ) x ∈ sector D V Ω S :=
  Submodule.mem_sInf.mpr fun K hK => hK.2.2.1 u x (Submodule.mem_sInf.mp hx K hK)

theorem compress_mem {X : operators E} (hX : X ∈ S)
    {x : D.regular V} (hx : x ∈ sector D V Ω S) :
    D.compress V X x ∈ sector D V Ω S :=
  Submodule.mem_sInf.mpr fun K hK => hK.2.2.2.1 X hX x (Submodule.mem_sInf.mp hx K hK)

theorem adjoint_mem {X : operators E} (hX : X ∈ S)
    {x : D.regular V} (hx : x ∈ sector D V Ω S) :
    star (D.compress V X) x ∈ sector D V Ω S :=
  Submodule.mem_sInf.mpr fun K hK => hK.2.2.2.2 X hX x (Submodule.mem_sInf.mp hx K hK)

theorem minimal {K : Submodule ℂ (D.regular V)} (hc : IsClosed (K : Set (D.regular V)))
    (hΩ : Ω ∈ K) (ht : ∀ u : ℝ, ∀ x ∈ K, D.dynamics V (u:ℂ) x ∈ K)
    (hX : ∀ X ∈ S, ∀ x ∈ K, D.compress V X x ∈ K)
    (hY : ∀ X ∈ S, ∀ x ∈ K, star (D.compress V X) x ∈ K) :
    sector D V Ω S ≤ K := sInf_le ⟨hc,hΩ,ht,hX,hY⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Sector
end
