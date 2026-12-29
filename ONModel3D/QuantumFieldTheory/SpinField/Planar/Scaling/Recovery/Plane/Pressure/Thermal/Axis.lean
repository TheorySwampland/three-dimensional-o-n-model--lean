module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Chart.Network
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Exterior
import Mathlib.Tactic.FinCases

/-! Directed coordinate bonds of a finite periodic network. A chart
can reverse one of the axes on crossing a glued face. Its orientation
along each coordinate line is constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal

open StatisticalMechanics PhaseDiagram

open XY.Current (internalBonds mem_internal)

variable {V X T : Type}

/-- Each site lists exactly one positive bond in each coordinate direction. -/
def axis (d : Fin 3 → V → V) : Network V (V × Fin 3) :=
  ⟨Prod.fst,fun e => d e.2 e.1⟩

def dirs (t : T → T) (f g : X → X) : Fin 3 → T × X → T × X :=
  ![Prod.map t id,Prod.map id f,Prod.map id g]

def period (t : T → T) (f g : X → X) : Network (T × X) ((T × X) × Fin 3) :=
  axis (dirs t f g)

theorem dirs_injective {t : T → T} {f g : X → X} (ht : Function.Injective t)
    (hf : Function.Injective f) (hg : Function.Injective g) (j : Fin 3) :
    Function.Injective (dirs t f g j) := by
  fin_cases j
  · exact ht.prodMap Function.injective_id
  · exact Function.injective_id.prodMap hf
  exact Function.injective_id.prodMap hg

/-- An unfolded chart records the physical orientation of each incident bond. -/
structure Unfolding (d : Fin 3 → V → V) (n : ℕ) where
  point : Site → V
  reverse : Site → Fin 3 → Bool
  inj : Set.InjOn point (↑(box n) : Set Site)
  orient : ∀ x j, x ∈ box n → x + Pi.single j 1 ∈ box n →
    reverse x j = reverse (x + Pi.single j 1) j
  step : ∀ x j, x ∈ box n → x + Pi.single j 1 ∈ box n →
    if reverse x j then d j (point (x + Pi.single j 1)) = point x
    else d j (point x) = point (x + Pi.single j 1)

namespace Unfolding

variable {d : Fin 3 → V → V} {n : ℕ} (u : Unfolding d n)

def base (e : LatticeBond) : Site := if u.reverse e.1 e.2 then target e else e.1

def index (e : LatticeBond) : V × Fin 3 := (u.point (u.base e),e.2)

theorem base_mem {e : LatticeBond} (he : e ∈ internalBonds (box n)) :
    u.base e ∈ box n := by
  unfold base
  split_ifs
  · exact (mem_internal.mp he).2
  exact (mem_internal.mp he).1

theorem base_reverse {e : LatticeBond} (he : e ∈ internalBonds (box n)) :
    u.reverse (u.base e) e.2 = u.reverse e.1 e.2 := by
  obtain ⟨hx,hy⟩ := mem_internal.mp he
  unfold base
  split_ifs
  · exact (u.orient _ _ hx hy).symm
  rfl

theorem index_inj : Set.InjOn u.index (↑(internalBonds (box n)) : Set LatticeBond) := by
  rintro ⟨x,i⟩ hx ⟨y,j⟩ hy he
  have hd : i = j := congrArg Prod.snd he
  subst j
  have hb : u.base (x,i) = u.base (y,i) :=
    u.inj (u.base_mem hx) (u.base_mem hy) (congrArg Prod.fst he)
  have hrev : u.reverse x i = u.reverse y i :=
    (u.base_reverse hx).symm.trans ((congrArg (fun z => u.reverse z i) hb).trans (u.base_reverse hy))
  simp only [base,target,hrev] at hb
  split_ifs at hb
  · exact Prod.ext (add_right_cancel hb) rfl
  exact Prod.ext hb rfl

end Unfolding

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal
end
