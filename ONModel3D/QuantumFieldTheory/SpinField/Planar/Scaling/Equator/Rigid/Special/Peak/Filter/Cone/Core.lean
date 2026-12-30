module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Direction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! The algebraic sum of the radial layers. Time generators agree
on that sum with the radial raising and lowering blocks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone

open Thermal.Dose.Transport.Physical (unitRadial)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Thermal.Dose.Transport.Physical (Heats radial radial_apply)
open Filter Set
open Real (exp log)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {x y : H} {a b r s t w : ℝ}

variable [CompleteSpace H] {d e : ℝ}
local notation "T" => unitRadial J l p

variable {A B : ℝ → H →L[ℂ] H} {K : H →L[ℂ] H}

open Ray (lower raise)

def core (K : H →L[ℂ] H) : Submodule ℂ H := ⨆ d, layer K d

def common (J : Conjugation H) (p : ℝ → H →L[ℂ] H) : Submodule ℂ H :=
  domain p ⊓ domain (dual J p)

def energy (J : Conjugation H) (p : ℝ → H →L[ℂ] H) : Module.End ℂ H :=
  (1/2:ℝ) • (generator p + generator (dual J p))

def edge (J : Conjugation H) (p : ℝ → H →L[ℂ] H) : Module.End ℂ H :=
  (1/2:ℝ) • (generator p - generator (dual J p))

def dilate (l : Flow (Motion H)) : Module.End ℂ H := -generator (stretch l)

def rise (J : Conjugation H) (l : Flow (Motion H)) (p : ℝ → H →L[ℂ] H) :
    Module.End ℂ H := edge J p - dilate l

def fall (J : Conjugation H) (l : Flow (Motion H)) (p : ℝ → H →L[ℂ] H) :
    Module.End ℂ H := edge J p + dilate l

section Core

omit [CompleteSpace H]

theorem layer_core (hx : x ∈ layer K d) : x ∈ core K :=
  Submodule.mem_iSup_of_mem d hx

theorem sublevel_core (hx : x ∈ sublevel K d) : x ∈ core K := by
  have hm : sublevel K d ≤ core K := iSup_le fun e => le_iSup (layer K) e.val
  exact hm hx

theorem core_sublevel (hx : x ∈ core K) : ∃ d, x ∈ sublevel K d := by
  refine Submodule.iSup_induction (layer K) (motive := fun x => ∃ d, x ∈ sublevel K d)
    hx (fun e _ hy => ⟨e,layer_le_sublevel le_rfl hy⟩)
    ⟨0,Submodule.zero_mem _⟩ ?_
  rintro x y ⟨a,ha⟩ ⟨b,hb⟩
  have hm {d : ℝ} (hd : d ≤ max a b) : sublevel K d ≤ sublevel K (max a b) :=
    iSup_le fun e => layer_le_sublevel (le_trans e.property hd)
  exact ⟨_,Submodule.add_mem _ (hm (le_max_left ..) ha) (hm (le_max_right ..) hb)⟩

theorem core_map (U : Module.End ℂ H) (h : ∀ d, ∀ x ∈ layer K d, U x ∈ core K)
    (hx : x ∈ core K) : U x ∈ core K := by
  have hu : core K ≤ (core K).comap U := iSup_le fun d => h d
  exact hu hx

theorem core_eq (U V : Module.End ℂ H) (h : ∀ d, ∀ x ∈ layer K d, U x = V x)
    (hx : x ∈ core K) : U x = V x := by
  have hu : core K ≤ LinearMap.ker (U-V) :=
    iSup_le fun d x hx => sub_eq_zero.mpr (h d x hx)
  exact sub_eq_zero.mp (hu hx)

end Core

theorem Split.common_left (h : Split p A B) : common J p ≤ common J A :=
  fun _ hx => ⟨h.first_domain hx.1,(h.conjugate J).first_domain hx.2⟩

variable (hh : Heats J l p) (hs : Levels (unitRadial J l p))
include hh hs

theorem core_common : core T ≤ common J p :=
  iSup_le fun _ _ hx => ⟨(heat_rate hh hs hx).mem,(dual_rate hh hs hx).mem⟩

theorem energy_apply (hx : x ∈ layer T d) : energy J p x = d • x := by
  rw [energy, LinearMap.smul_apply, LinearMap.add_apply,
    (heat_rate hh hs hx).generator_eq, (dual_rate hh hs hx).generator_eq]
  module

theorem edge_apply (hx : x ∈ layer T d) :
    edge J p x = (1/2:ℝ) • (lower J l p d x + raise J l p d x) := by
  rw [edge, LinearMap.smul_apply, LinearMap.sub_apply,
    (heat_rate hh hs hx).generator_eq, (dual_rate hh hs hx).generator_eq]
  module

theorem dilate_apply (hx : x ∈ layer T d) :
    dilate l x = (1/2:ℝ) • (lower J l p d x - raise J l p d x) := by
  rw [dilate, LinearMap.neg_apply, (stretch_rate hh hs hx).generator_eq, neg_neg]

theorem rise_apply (hx : x ∈ layer T d) : rise J l p x = raise J l p d x := by
  rw [rise,LinearMap.sub_apply,edge_apply hh hs hx,dilate_apply hh hs hx]
  module

theorem fall_apply (hx : x ∈ layer T d) : fall J l p x = lower J l p d x := by
  rw [fall,LinearMap.add_apply,edge_apply hh hs hx,dilate_apply hh hs hx]
  module

theorem rise_layer (hx : x ∈ layer T d) : rise J l p x ∈ layer T (d+1) := by
  rw [rise_apply hh hs hx]
  exact Ray.raise_mem d x

theorem fall_layer (hx : x ∈ layer T d) : fall J l p x ∈ layer T (d-1) := by
  rw [fall_apply hh hs hx]
  exact Ray.lower_mem d x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone
end
