module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Trace.Whole

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Fan

open Network Network.Flow Finset Function
open Slot (Mass Local point)
open Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Report (tile)
open Initial.Place (act stack_mem)
open Mark.Tree (nodes)
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u : ℝ} {m M N n a c : ℕ}
    (Y : Fan F m M N n u) {s : Finset (Fin n)}
    (hs : Span Y.bin M N a c s) (hk : Y.k ∉ s) (ha : a ≤ M)

local notation "E" => Mass F u
local notation "W" => Local F u

variable (η : Wide) (hA : 1 ≤ F.protect) (L : Mass F u →L[ℝ] ℝ)

def observe (V : Fin n → E) (a : ℕ) : E →L[ℝ] ℝ :=
  if h : a ≤ M then L.comp (Y.attach (Y.span_future h) (Y.not_future a) h η hA V) else L

def read (a : ℕ) (V : Fin n → E) := Y.observe η hA L V a (V Y.k)

theorem read_phase (V : Fin n → E) (ha : a ≤ M) :
    Y.read η hA L a V = L (Y.group (Y.span_future ha) (Y.not_future a) ha η hA V) := by
  rw [read,observe,dite_eq_left ha,ContinuousLinearMap.comp_apply,Y.attach_apply,update_eq_self]
  rfl

theorem read_update (a : ℕ) (V : Fin n → E) (x : E) :
    Y.read η hA L a (update V Y.k x) = Y.observe η hA L V a x := by
  rw [read,update_self,observe,observe]
  split
  · rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,Y.attach_apply,
      Y.attach_apply,update_idem]
  rfl

theorem read_many (hL : Tested L) (a : ℕ) (h : a ≤ M ∨ a = N) :
    Many (insert Y.k (Y.future a)) (Y.read η hA L a) := by
  rcases h with h|rfl
  · obtain ⟨T,hT⟩ := hL
    have he (V : Fin n → E) := (Y.read_phase η hA L V h).trans (hT _)
    rw [funext he]
    exact Y.group_many _ _ _ η hA T
  rw [Y.future_terminal]
  have he (V : Fin n → E) : Y.read η hA L a V = L (V Y.k) := by
    rw [read,observe,dite_eq_right Y.b.terminal.not_ge]
  rw [funext he]
  constructor
  · intro V i hi
    have hi' : i = Y.k := by simpa using hi
    subst i
    simpa only [update_self] using hL
  intro V i hi x
  have hi' : Y.k ≠ i := fun h => hi (h ▸ mem_insert_self _ _)
  rw [update_of_ne hi']

theorem group_point (x : Fin n → W) :
    Y.group hs hk ha η hA (fun i => point η (x i)) = point η (Y.block hs hk ha x) :=
  (Y.layout hs hk ha).product_point η hA Y.small (x ∘ Y.index s)

theorem read_point (a : ℕ) (x : Fin n → W) :
    Y.read η hA L a (fun i => point η (x i)) = L (point η (Y.whole a x)) := by
  by_cases h : a ≤ M
  · rw [Y.read_phase η hA L _ h,Y.group_point,whole,dite_eq_left h]
  rw [read,observe,dite_eq_right h,whole,dite_eq_right h]

def Permutes (η : Wide) (L : E →L[ℝ] ℝ) :=
  ∀ x y : W, nodes x.val = nodes y.val → L (point η x) = L (point η y)

include hs hk ha in
theorem regroup_read (he : Margin Y.bin N (univ.erase Y.k) a c s)
    (hL : Tested L) (hp : Permutes η L) (V : Fin n → E) (z : E) :
    Y.observe η hA L V a z =
      Y.observe η hA L V c (Y.attach hs hk ha η hA V z) := by
  have hf := Y.read_many η hA L hL _ hs.start
  rw [Y.split_future hs ha he] at hf
  have hg := (Y.read_many η hA L hL _ hs.stop).substitute (mem_insert_self _ _)
    (Y.future_disjoint hs hk) _ (Y.group_many hs hk ha η hA)
  have ht := hf.agree η hg
  have hd (x : Fin n → W) :
      Y.read η hA L a (fun i => point η (x i)) = Y.read η hA L c
        (update (fun i => point η (x i)) Y.k (Y.group hs hk ha η hA (fun i => point η (x i)))) := by
    rw [Y.group_point]
    have hu : update (fun i => point η (x i)) Y.k (point η (Y.block hs hk ha x)) =
        fun i => point η (update x Y.k (Y.block hs hk ha x) i) := by
      funext i
      by_cases hi : i = Y.k <;> simp [hi]
    rw [hu,Y.read_point,Y.read_point]
    exact hp _ _ (Y.regroup hs hk ha he x)
  have hv := congrFun (ht hd) (update V Y.k z)
  rw [Y.read_update,update_idem,Y.read_update] at hv
  rw [Y.attach_apply]
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Fan
end
